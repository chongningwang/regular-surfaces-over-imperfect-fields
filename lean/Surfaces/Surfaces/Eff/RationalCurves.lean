/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Albanese
public import TauCeti.AlgebraicGeometry.AbelianVariety.RationalCurves
public import Surfaces.Red.Models.Resolution.Descent

/-! # Rational curves, point blowups and maps to para-abelian varieties

Only geometric fibers enter the induction. They may be nonreduced after
extending an imperfect field. A surjection from a projective line to the
underlying space of the exceptional fiber suffices.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k : Type u} [Field k] {X Y Z P : Scheme.{u}} {π : P ⟶ Spec (.of k)}

/-- Over a closed field the para-abelian variety itself has an abelian variety
structure, up to isomorphism over the base. -/
theorem ParaAbelian.abelian [IsAlgClosed k] (h : ParaAbelian k π) :
    ∃ (A : AbelianVariety k) (e : A.toScheme ≅ P), e.hom ≫ π = A.toOver.hom := by
  obtain ⟨_, G, grp, v, prop, gi, t⟩ := h
  let ψ : AlgebraicClosure k →ₐ[k] k := IsAlgClosed.lift
  let g := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have eq : g ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) = 𝟙 _ := by
    unfold g
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ψ.commutes x))
  let _ : GrpObj (Over.mk G.hom) := grp
  let A : AbelianVariety k :=
    ⟨Over.mk (pullback.snd G.hom g), Over.grpObjMkPullbackSnd,
      inferInstanceAs (IsProper (pullback.snd G.hom g)),
      inferInstanceAs (GeometricallyIntegral (pullback.snd G.hom g))⟩
  have T := (IsPullback.of_hasPullback G.hom g).paste_horiz t
  rw [eq] at T
  have := T.isIso_fst_of_isIso
  exact ⟨A, asIso (pullback.fst G.hom g ≫ v), T.w.trans (Category.comp_id _)⟩

/-- All morphisms from the projective line over k have one-point image. -/
@[expose] def NoRationalCurves (π : P ⟶ Spec (.of k)) : Prop :=
  ∀ g : (projectiveLine.toOver k).left ⟶ P, g ≫ π = (projectiveLine.toOver k).hom →
    (Set.range g).Subsingleton

theorem ParaAbelian.noRationalCurves [IsAlgClosed k] (h : ParaAbelian k π) :
    NoRationalCurves π := by
  obtain ⟨A, e, he⟩ := h.abelian
  intro g hg
  let f : projectiveLine.toOver k ⟶ A.toOver :=
    Over.homMk (g ≫ e.inv) (by rw [← he, Category.assoc, e.inv_hom_id_assoc, hg])
  obtain ⟨c, hc, -⟩ := projectiveLine.existsUnique_constant A f
  have eq : g = (projectiveLine.toOver k).hom ≫ c.left ≫ e.hom := by
    have h' : g ≫ e.inv = (projectiveLine.toOver k).hom ≫ c.left := congrArg (·.left) hc
    rw [← Category.assoc, ← h', Category.assoc, e.inv_hom_id, Category.comp_id]
  rw [eq]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact congrArg (c.left ≫ e.hom) (Subsingleton.elim (α := PrimeSpectrum k) _ _)

/-- The part of the point blowup description needed after extending the field. -/
structure RationalFibers (β : Y ⟶ Spec (.of k)) (f : X ⟶ Y) : Prop where
  proper : IsProper f
  contraction : IsContraction f
  fibers : ∀ y : Y, (f ⁻¹' {y}).Subsingleton ∨
    ∃ i : (projectiveLine.toOver k).left ⟶ X,
      i ≫ f ≫ β = (projectiveLine.toOver k).hom ∧ Set.range i = f ⁻¹' {y}

theorem RationalFibers.descend {β : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    (h : RationalFibers β f) (no : NoRationalCurves π) (a : X ⟶ P)
    (ha : a ≫ π = f ≫ β) :
    ∃ b : Y ⟶ P, b ≫ π = β ∧ f ≫ b = a := by
  have := h.proper
  have := h.contraction
  have constant : Function.FactorsThrough a f := by
    intro x x' eq
    have mem : x' ∈ f ⁻¹' {f x} := eq.symm
    rcases h.fibers (f x) with sub | ⟨i, hi, e⟩
    · exact congrArg a (sub (Set.mem_preimage.mpr rfl) mem)
    · have c := no (i ≫ a) (by rw [Category.assoc, ha, hi])
      obtain ⟨u, hu⟩ := (show x ∈ Set.range i by rw [e]; rfl)
      obtain ⟨v, hv⟩ := (show x' ∈ Set.range i by rw [e]; exact mem)
      rw [← hu, ← hv]
      exact c (Set.mem_range_self u) (Set.mem_range_self v)
  obtain ⟨b, hb, -⟩ := f.existsUnique_comp_eq_of_universallyClosed (fun _ ↦ inferInstance)
    a constant
  exact ⟨b, (cancel_epi f).mp (by rw [← Category.assoc, hb, ha]), hb⟩

/-- A finite sequence of point blowups viewed on a geometric fiber. -/
inductive PointTower {Y : Scheme.{u}} (β : Y ⟶ Spec (.of k)) :
    {X : Scheme.{u}} → (X ⟶ Y) → Prop
  | id : PointTower β (𝟙 _)
  | step {X Z : Scheme.{u}} (f : X ⟶ Z) {r : Z ⟶ Y} (rest : PointTower β r)
      (blowup : RationalFibers (r ≫ β) f) : PointTower β (f ≫ r)

theorem PointTower.descend {β : Y ⟶ Spec (.of k)} {r : X ⟶ Y}
    (h : PointTower β r) (no : NoRationalCurves π) (a : X ⟶ P)
    (ha : a ≫ π = r ≫ β) : ∃ b : Y ⟶ P, b ≫ π = β ∧ r ≫ b = a := by
  induction h with
  | id => exact ⟨a, ha.trans (Category.id_comp _), Category.id_comp _⟩
  | step f rest step ih =>
    obtain ⟨b, hb, eb⟩ := step.descend no a (ha.trans (Category.assoc _ _ _))
    obtain ⟨c, hc, ec⟩ := ih b hb
    exact ⟨c, hc, by rw [Category.assoc, ec, eb]⟩

end Surfaces.Eff
