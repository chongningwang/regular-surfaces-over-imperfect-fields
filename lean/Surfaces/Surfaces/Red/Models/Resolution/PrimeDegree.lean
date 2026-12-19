/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Image
public import Surfaces.Red.Intersection.Vertical
public import Surfaces.Red.Models.Resolution.Ruling

/-! # Degree of a prime curve over the normal base of a ruling

A dominant map from a prime curve is finite flat, even for a singular prime.
Its rank is the degree of the function field extension. Rank one gives an
isomorphism and the resulting retraction gives exact constants on the section.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Model.CurveRuling

open RegularSurface Scheme.Modules LineBundleClass

universe u

variable {k : Type u} [Field k] {A B : Model k} (r : CurveRuling A B)
  (t : CodimensionOnePoint A.X)

abbrev onPrime := (prime t).subschemeι ≫ r.f

/-- Degree over the generic point, counting inseparable degree as well. -/
@[expose] def degree : ℕ := by
  classical
  have := r.integral
  exact if h : IsDominant (r.onPrime t) then
    Module.finrank (r.onPrime t).functionFieldMap.hom.fieldRange (prime t).subscheme.functionField
  else 0

theorem over_base :
    let _ := curveOver k t
    r.onPrime t ≫ r.base = (prime t).subscheme ↘ Spec (.of k) := by
  have := r.over
  rw [onPrime, f, Category.assoc, Category.assoc, r.comm, HomIsOver.comp_over]
  rfl

theorem proper_onPrime : IsProper (r.onPrime t) := by
  let _ := curveOver k t
  have := A.regular.prime_curve t
  have := r.proper
  have : IsProper (r.onPrime t ≫ r.base) := by rw [r.over_base]; infer_instance
  exact IsProper.of_comp _ r.base

theorem finite_flat [IsDominant (r.onPrime t)] :
    IsFinite (r.onPrime t) ∧ Flat (r.onPrime t) := by
  let _ := curveOver k t
  have := A.regular.prime_curve t
  have := r.integral
  have := r.normal
  have := r.proper
  have := isNoetherian_of_finiteType r.base
  have := r.proper_onPrime t
  have (y : CodimensionOnePoint r.C) :
      IsDiscreteValuationRing (r.C.presheaf.stalk (y : r.C)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ y.property
  have := Scheme.valuationRing_stalk_of_topologicalKrullDim_le_one r.dim.le
  refine ⟨Curve.finite_of_not_closed k _ ?_, (r.onPrime t).flat_of_isDominant_of_valuationRing⟩
  rw [(r.onPrime t).genericPoint_eq_of_isDominant]
  intro closed
  have eq (x : r.C) : x = genericPoint r.C := (genericPoint_specializes x).mem_closed closed rfl
  have sub : Subsingleton r.C := ⟨fun x y ↦ (eq x).trans (eq y).symm⟩
  have zero := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr sub
  rw [r.dim] at zero
  contradiction

theorem rank [dom : IsDominant (r.onPrime t)] (y : r.C) :
    (r.onPrime t).finrank y = r.degree t := by
  have := r.integral
  obtain ⟨fin, flat⟩ := r.finite_flat t
  rw [(r.onPrime t).finrank_eq_finrank_fieldRange_functionFieldMap]
  simp [degree, dom]

theorem degree_pos_iff : 0 < r.degree t ↔ IsDominant (r.onPrime t) := by
  constructor
  · intro pos
    by_contra bad
    simp [degree, bad] at pos
  · intro dom
    obtain ⟨fin, flat⟩ := r.finite_flat t
    rw [← r.rank t (r.onPrime t (genericPoint (prime t).subscheme))]
    exact (r.onPrime t).one_le_finrank_map _

/-- The geometric section criterion in Lemma 4.4. -/
theorem isIso_iff_degree_one : IsIso (r.onPrime t) ↔ r.degree t = 1 := by
  constructor
  · intro iso
    have := r.integral
    rw [← r.rank t (genericPoint r.C), (r.onPrime t).finrank_eq_one_of_isIso]
    rfl
  · intro one
    have := (r.degree_pos_iff t).mp (by omega)
    obtain ⟨fin, flat⟩ := r.finite_flat t
    exact (r.onPrime t).isIso_iff_finrank_eq.mpr (funext fun y ↦ (r.rank t y).trans one)

/-- A prime mapping to a closed point factors through its one-point image. -/
theorem contracted_of_closed_image (cl : IsClosed {r.f (t : A.X)}) : Contracted r.f t := by
  have : IsProper ((prime t).subschemeι ≫ r.f) := r.proper_onPrime t
  exact contracted_of_closed r.f t cl

/-- A nondominant prime has one-point image. -/
theorem contracted_of_degree_zero (zero : r.degree t = 0) : Contracted r.f t := by
  have := r.integral
  have nd : ¬ IsDominant (r.onPrime t) := mt (r.degree_pos_iff t).mpr (by omega)
  have cl := Scheme.isClosed_singleton_of_ne_genericPoint r.dim.le
    (mt isDominant_iff_genericPoint_eq.mpr nd)
  apply r.contracted_of_closed_image t
  simpa only [onPrime, Scheme.Hom.comp_apply, prime,
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton] using cl

/-- A section is a retract of the surface, so every global function on it
extends to a constant function on the surface. -/
theorem weight_of_isIso (iso : IsIso (r.onPrime t)) : weight k t = 1 := by
  let _ := curveOver k t
  let i := (prime t).subschemeι
  let g := r.f ≫ inv (r.onPrime t)
  have split : i ≫ g = 𝟙 _ := by
    rw [show i ≫ g = r.onPrime t ≫ inv (r.onPrime t) from (Category.assoc _ _ _).symm,
      IsIso.hom_inv_id]
  suffices Function.Surjective (baseRingToGlobalSections k (prime t).subscheme) by
    exact congrArg (Nat.cast : ℕ → ℤ)
      (finrank_cohomology_zero_trivial_eq_one_of_surjective k this)
  intro b
  obtain ⟨a, eq⟩ := A.regular.constants.2 (g.appTop b)
  refine ⟨a, ?_⟩
  rw [baseRingToGlobalSections_apply]
  change (i ≫ A.X ↘ Spec (.of k)).appTop _ = b
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← baseRingToGlobalSections_apply,
    eq, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, split]
  simp

/-- The intersection against a class from the base measures the same degree,
including when the prime is vertical. -/
theorem projection (L : LineBundleClass r.C) :
    let _ : r.C.Over (Spec (.of k)) := ⟨r.base⟩
    let _ := curveOver k t
    intersectionNumber k (r.onPrime t) L = r.degree t * eulerDegree k L := by
  intro overC overT
  by_cases dom : IsDominant (r.onPrime t)
  · have := r.integral
    have : IsProper (r.C ↘ Spec (.of k)) := r.proper
    have : r.C.IsCurveOver k := ⟨r.dim⟩
    have := A.regular.prime_curve t
    have : (r.onPrime t).IsOver (Spec (.of k)) := ⟨r.over_base t⟩
    obtain ⟨fin, _⟩ := r.finite_flat t
    rw [intersectionNumber_def, Curve.degree k]
    simp [degree, dom]
  · have zero := Nat.eq_zero_of_not_pos (mt (r.degree_pos_iff t).mp dom)
    obtain ⟨_, g, j, eq, x, hx⟩ := r.contracted_of_degree_zero t zero
    rw [zero, Nat.cast_zero, zero_mul]
    exact intersectionNumber_eq_zero_of_eq_comp k _ g j eq hx L

end Surfaces.Red.Model.CurveRuling
