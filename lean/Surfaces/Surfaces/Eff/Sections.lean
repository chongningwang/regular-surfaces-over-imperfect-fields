/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.HorizontalAlbanese
public import Surfaces.Eff.NegativeRuling

/-! # Degree-one horizontal curves

An integral morphism of degree one to a normal scheme has an inverse
by the universal property of normalization. A section of a ruling on a
surface with exact constants then has the same field of constants.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules

variable {k : Type u} [Field k] {T B S : Scheme.{u}}

theorem iso_of_horizontal_one [IsIntegral T] [IsIntegral B] [IsNormalScheme B]
    (σ : T ⟶ B) [IsIntegralHom σ] (hd : horizontalDegree σ = 1) : IsIso σ := by
  have dom := horizontal_dominant (hd.symm ▸ Nat.one_pos : 0 < horizontalDegree σ)
  let _ := σ.functionFieldMap.hom.toAlgebra
  have deg : Module.finrank B.functionField T.functionField = 1 := by
    rw [← hd, horizontal_eq]
    exact Algebra.finrank_eq_of_equiv_equiv σ.functionFieldMap.hom.rangeRestrictFieldEquiv
      (RingEquiv.refl _) rfl
  have : IsIso σ.functionFieldMap := (ConcreteCategory.isIso_iff_bijective _).mpr
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp deg)
  have : IsIso (Spec.map σ.functionFieldMap) := inferInstance
  let v := Spec.map σ.functionFieldMap
  let i := T.fromSpecStalk (genericPoint T)
  obtain ⟨g, r, l⟩ := extend_generic (𝟙 B) σ (inv v ≫ i) (by
    rw [Category.comp_id, Category.assoc, ← σ.SpecMap_functionFieldMap_fromSpecStalk,
      IsIso.inv_hom_id_assoc])
  refine ⟨g, ?_, r⟩
  apply ext_of_isDominant_of_isSeparated σ _ i
  · rw [← Category.assoc, ← σ.SpecMap_functionFieldMap_fromSpecStalk, Category.assoc,
      l, IsIso.hom_inv_id_assoc, Category.comp_id]
  rw [Category.assoc, r, Category.comp_id, Category.id_comp]

variable [S.Over (Spec (.of k))] (h : RegularSurface k S) [B.Over (Spec (.of k))]
  [B.IsCurveOver k] [IsNormalScheme B] {g : S ⟶ B} [IsDominant g]
  (base : g ≫ B ↘ Spec (.of k) = S ↘ Spec (.of k))
  {i : CodimensionOnePoint S}

include h base in
omit [IsDominant g] in
theorem section_iso (one : horizontalDegree (onPrime g i) = 1) : IsIso (onPrime g i) := by
  let _ := curveOver k i
  have := h.prime_curve i
  have := horizontal_dominant (one.symm ▸ Nat.one_pos : 0 < horizontalDegree (onPrime g i))
  have := over_curve_finite (onPrime g i) (k := k) (by rw [onPrime, Category.assoc, base]; rfl)
  exact iso_of_horizontal_one _ one

include h base in
theorem section_constants (one : horizontalDegree (onPrime g i) = 1) :
    let _ := curveOver k i
    Function.Bijective (baseRingToGlobalSections k (prime i).subscheme) := by
  intro _
  have := h.integral
  have := section_iso h base one
  have e : (prime i).subscheme ↘ Spec (.of k) = onPrime g i ≫ B ↘ Spec (.of k) := by
    rw [onPrime, Category.assoc, base]
    rfl
  exact descend_constants (g ≫ inv (onPrime g i))
    (by rw [e, Category.assoc, IsIso.inv_hom_id_assoc, base]) h.constants

include h base in
theorem section_genus (one : horizontalDegree (onPrime g i) = 1)
    (gen : (curveGenus k i : ℤ) = weight k i) :
    let _ := curveOver k i
    let _ := h.prime_curve i
    Scheme.genus k (prime i).subscheme = 1 := by
  intro _ _
  have w := finrank_cohomology_zero_trivial_eq_one_of_surjective k (section_constants h base one).2
  rw [Scheme.genus_def]
  exact Nat.cast_injective (R := ℤ) (gen.trans (congrArg Nat.cast w))

end Surfaces.Eff
