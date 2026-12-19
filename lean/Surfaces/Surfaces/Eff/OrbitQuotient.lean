/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.OrbitDatum

/-! # Descending a finite equivariant map along a finite flat torsor
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {S : Scheme.{u}} {H A B Y Z T : Over S} [GrpObj H] {U V : Scheme.{u}}

variable {c : PointAction H Y} {d : PointAction H A} {π : Y ⟶ A} {v : A ⟶ B}

open Limits

namespace FiniteTorsor

variable (h : FiniteTorsor d v) (e : Equivariant c d π)

local instance finite_mk (f : U ⟶ V) [IsFinite f] : IsFinite (Over.mk f).hom :=
  inferInstanceAs (IsFinite f)

include h e

theorem of_square {q : Y ⟶ Z} {r : Z ⟶ B}
    (sq : IsPullback q.left π.left r.left v.left)
    (same : ∀ {W : Over S} (s : W ⟶ H) (x : W ⟶ Y), c.act s x ≫ q = x ≫ q) :
    FiniteTorsor c q := by
  refine of_points (MorphismProperty.of_isPullback sq.flip h.finite)
    (MorphismProperty.of_isPullback sq.flip h.flat)
    (MorphismProperty.of_isPullback sq.flip h.surjective)
    same ?_
  intro T x y g
  have u : q ≫ r = π ≫ v := Over.OverMorphism.ext sq.w
  have eq : (x ≫ π) ≫ v = (y ≫ π) ≫ v := by
    rw [Category.assoc, Category.assoc, ← u, ← Category.assoc, g, Category.assoc]
  obtain ⟨s, hs, _⟩ := h.relation _ _ eq
  have a : c.act s x = y := by
    apply Over.OverMorphism.ext
    apply sq.hom_ext
    · exact congrArg Over.Hom.left ((same s x).trans g)
    · exact congrArg Over.Hom.left ((e s x).trans hs)
  exact ⟨s, a, fun t ht ↦ h.action_free e t s x (ht.trans a.symm)⟩

theorem datum_invariant [IsFinite π.left] [IsFinite v.left]
    (D : TauCeti.DescentDatum v.left (Over.mk π.left))
    (orb : c.Orbit (pullback.snd v.left (π.left ≫ v.left)) D.act)
    (s : T ⟶ H) (x : T ⟶ Y) :
    (c.act s x).left ≫ D.toDescended = x.left ≫ D.toDescended := by
  let a := (c.act s x ≫ π).left
  have eq : a ≫ v.left = x.left ≫ π.left ≫ v.left := by
    rw [← Category.assoc]
    exact congrArg Over.Hom.left (h.orbit_image e s x)
  let l := pullback.lift a x.left eq
  have p : l ≫ pullback.fst _ _ = a := pullback.lift_fst ..
  have q : l ≫ pullback.snd _ _ = x.left := pullback.lift_snd ..
  have u := orb.pre l
  rw [q] at u
  have m : (c.act s x).left = l ≫ D.act := by
    apply (h.transport e _ _ eq).unique ⟨c.orbit s x, rfl⟩
    exact ⟨u, (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) D.act_hom).trans p)⟩
  rw [m, Category.assoc, D.act_toDescended, ← Category.assoc]
  exact congrArg (· ≫ D.toDescended) q

/-- An equivariant finite scheme over the total space of an H-torsor
descends to a finite scheme over its base, with an H-torsor as quotient map. -/
theorem quotient [IsFinite π.left] :
    ∃ (Z : Over S) (q : Y ⟶ Z) (r : Z ⟶ B),
      IsFinite r.left ∧ FiniteTorsor c q ∧ IsPullback q.left π.left r.left v.left := by
  have := h.finite
  have := h.flat
  have := h.surjective
  obtain ⟨D, orb⟩ := h.datum_exists e
  let Z := Over.mk (D.descended.hom ≫ B.hom)
  let r : Z ⟶ B := Over.homMk D.descended.hom rfl
  have hr : IsFinite r.left := inferInstanceAs (IsFinite D.descended.hom)
  let q : Y ⟶ Z := Over.homMk D.toDescended (by
    change D.toDescended ≫ D.descended.hom ≫ B.hom = Y.hom
    rw [← Category.assoc, D.toDescended_hom, Category.assoc, Over.w]
    exact Over.w π)
  have sq : IsPullback q.left π.left r.left v.left := D.isPullback_toDescended
  refine ⟨Z, q, r, hr, h.of_square e sq ?_, sq⟩
  exact fun {_} s x ↦ Over.OverMorphism.ext (h.datum_invariant e D orb s x)

end FiniteTorsor

end Surfaces.Eff
