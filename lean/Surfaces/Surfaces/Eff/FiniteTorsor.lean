/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Diagonal
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Finite flat torsors and their quotients

We formulate the torsor condition as a Cartesian square. Faithfully
flat descent for morphisms gives the categorical quotient, even when
the group is infinitesimal.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {S : Scheme.{u}} {H X Y Z T : Over S} [GrpObj H] {q : Y ⟶ X}
  {d : PointAction H Y}

/-- A finite faithfully flat cover with its scheme-theoretic torsor relation. -/
structure FiniteTorsor (d : PointAction H Y) (q : Y ⟶ X) : Prop where
  finite : IsFinite q.left
  flat : Flat q.left
  surjective : Surjective q.left
  square : IsPullback (d.act (fst H Y) (snd H Y)) (snd H Y) q q

namespace FiniteTorsor

theorem of_points (fin : IsFinite q.left) (fl : Flat q.left) (surj : Surjective q.left)
    (inv : ∀ {T} (s : T ⟶ H) (x : T ⟶ Y), d.act s x ≫ q = x ≫ q)
    (rel : ∀ {T} (x y : T ⟶ Y), x ≫ q = y ≫ q → ∃! s : T ⟶ H, d.act s x = y) :
    FiniteTorsor d q := by
  refine ⟨fin, fl, surj, IsPullback.mk' (inv _ _) ?_ ?_⟩
  · intro T f g e eq
    rw [d.natural, d.natural, eq] at e
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ eq
    exact (rel (g ≫ snd _ _) (d.act (g ≫ fst _ _) (g ≫ snd _ _))
      (inv _ _).symm).unique e rfl
  · intro T y x e
    obtain ⟨s, hs, -⟩ := rel x y e.symm
    exact ⟨lift s x, by rw [d.natural, lift_fst, lift_snd, hs], lift_snd _ _⟩

variable (h : FiniteTorsor d q)

include h

theorem relation (x y : T ⟶ Y) (eq : x ≫ q = y ≫ q) :
    ∃! s : T ⟶ H, d.act s x = y := by
  let l := h.square.lift y x eq.symm
  have fst_eq : l ≫ d.act (fst H Y) (snd H Y) = y := h.square.lift_fst _ _ _
  have snd_eq : l ≫ snd H Y = x := h.square.lift_snd _ _ _
  refine ⟨l ≫ fst _ _, by rw [d.natural, snd_eq] at fst_eq; exact fst_eq, ?_⟩
  intro s e
  have f : lift s x = l := h.square.hom_ext
    (by rw [d.natural, lift_fst, lift_snd, e, fst_eq]) ((lift_snd s x).trans snd_eq.symm)
  rw [← f, lift_fst]

theorem invariant (s : T ⟶ H) (x : T ⟶ Y) : d.act s x ≫ q = x ≫ q := by
  have e := congrArg (lift s x ≫ ·) h.square.w
  rwa [← Category.assoc, d.natural, lift_fst, lift_snd, ← Category.assoc, lift_snd] at e

theorem effective : EffectiveEpi q.left := by
  have := h.flat
  have := h.finite
  have := h.surjective
  infer_instance

/-- A morphism constant on the action descends uniquely to the base. -/
theorem descend (r : Y ⟶ Z) (inv : ∀ {T} (s : T ⟶ H) (x : T ⟶ Y),
    d.act s x ≫ r = x ≫ r) : ∃! f : X ⟶ Z, q ≫ f = r := by
  have := h.effective
  have agree {W : Scheme.{u}} (x y : W ⟶ Y.left) (e : x ≫ q.left = y ≫ q.left) :
      x ≫ r.left = y ≫ r.left := by
    let T := Over.mk (x ≫ Y.hom)
    let f : T ⟶ Y := Over.homMk x rfl
    let g : T ⟶ Y := Over.homMk y (by
      change y ≫ Y.hom = x ≫ Y.hom
      rw [← Over.w q, ← Category.assoc, ← Category.assoc, e])
    obtain ⟨s, eq, -⟩ := h.relation f g (Over.OverMorphism.ext e)
    have a := inv s f
    rw [eq] at a
    exact congrArg Over.Hom.left a.symm
  let f := EffectiveEpi.desc q.left r.left agree
  have fac : q.left ≫ f = r.left := EffectiveEpi.fac _ _ _
  have base : f ≫ Z.hom = X.hom := by
    rw [← cancel_epi q.left, ← Category.assoc, fac, Over.w, Over.w]
  refine ⟨Over.homMk f base, Over.OverMorphism.ext fac, fun g hg ↦ ?_⟩
  apply Over.OverMorphism.ext
  rw [← cancel_epi q.left]
  exact (congrArg Over.Hom.left hg).trans fac.symm

end FiniteTorsor

variable {A E : Over S} [GrpObj A] [GrpObj E] [IsCommMonObj E]
  {a : X ⟶ A} {v : E ⟶ A} [IsMonHom v]
  {i : H ⟶ E} [IsMonHom i]

namespace Translation

variable (d : Translation a v) (ker : IsPullback i (toUnit _) v η[A])

include ker in
omit [GrpObj E] [IsCommMonObj E] [GrpObj H] [IsMonHom v] [IsMonHom i] in
theorem finite_kernel (fin : IsFinite v.left) (fl : Flat v.left) :
    IsFinite H.hom ∧ Flat H.hom := by
  have sq : IsPullback i.left H.hom v.left η[A].left :=
    IsPullback.map (Over.forget S) ker
  exact ⟨MorphismProperty.of_isPullback sq fin, MorphismProperty.of_isPullback sq fl⟩

theorem torsor (fin : IsFinite v.left) (fl : Flat v.left) (s : Surjective v.left) :
    FiniteTorsor (d.diagonal ker) d.quotient :=
  .of_points (MorphismProperty.of_isPullback d.product_left.flip fin)
    (MorphismProperty.of_isPullback d.product_left.flip fl)
    (MorphismProperty.of_isPullback d.product_left.flip s)
    (d.invariant ker) (d.relation ker)

end Translation

end Surfaces.Eff
