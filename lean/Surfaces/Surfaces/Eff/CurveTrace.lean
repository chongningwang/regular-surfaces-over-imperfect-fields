/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DualizingAt
public import Surfaces.Eff.CurvePower
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Basic

/-! # The degree of a dualizing line on a regular projective curve

Top-degree Serre duality gives both ranks for the Euler characteristic
on a curve. We keep the dimension of the full field of constants in the
calculation.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules MonoidalCategory Trace

/-- The usual existence of an invertible dualizing sheaf for a
regular projective integral curve. The trace uses the given base field. -/
@[expose] def CurveDuality (k : Type u) [Field k] : Prop :=
  ∀ {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsNormalScheme X],
    ∃ ω : InvertibleSheaf X, DualizingAt k X 1 ω.obj

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {ω : InvertibleSheaf X}

theorem DualizingAt.ranks {n : ℕ} (can : DualizingAt k X n ω.obj)
    (L M : InvertibleSheaf X) [FiniteDimensional k (Cohomology L.obj n)]
    (eq : mk L * mk M = mk ω) :
    Module.finrank k (Cohomology L.obj n) = Module.finrank k (Cohomology M.obj 0) := by
  obtain ⟨tr, perfect⟩ := can
  obtain ⟨e⟩ := mk_eq_mk_iff.mp ((mk_tensorProduct L M).trans eq)
  let i := (InvertibleSheaf.tensorProductObjIso L M).symm ≪≫ e
  let F : Γ(M.obj, ⊤) →ₗ[k] Module.Dual k (Cohomology L.obj n) :=
    { toFun := fun s ↦ tr.comp (cohomologyMapBaseLinear k X (multiply L M s ≫ i.hom) n)
      map_add' := fun s t ↦ by
        rw [multiply_add, Preadditive.add_comp, cohomologyMapBaseLinear_add, LinearMap.comp_add]
      map_smul' := fun r s ↦ by
        rw [base_smul_globalSections, multiply_smul, Category.assoc, cohomologyMapBaseLinear_comp]
        ext z
        simp only [LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply]
        rw [← LinearMap.map_smul, ← LinearMap.map_smul, base_smul_cohomology, cohomology_smul]
        simp only [cohomologyMapBaseLinear_apply] }
  have bij : Function.Bijective F :=
    (perfect L.obj inferInstance).comp
      ((Iso.homCongr (Iso.refl L.obj) i).bijective.comp (multiply_bijective L M))
  rw [finrank_cohomology_zero_eq_finrank_globalSections,
    (LinearEquiv.ofBijective F bij).finrank_eq, Subspace.dual_finrank_eq]

variable [X.IsCurveOver k]

theorem DualizingAt.degree [IsNormalScheme X] (can : DualizingAt k X 1 ω.obj) :
    eulerDegree k (mk ω) = 2 * ((Scheme.genus k X : ℤ) -
      Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0)) := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have (x : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (x : X)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ x.property
  let O := InvertibleSheaf.trivial X
  have := finiteDimensional_cohomology_of_isCurveOver k O.obj 1
  have := finiteDimensional_cohomology_of_isCurveOver k ω.obj 1
  have a := can.ranks O ω (by rw [mk_trivial, one_mul])
  have b := can.ranks ω O (by rw [mk_trivial, mul_one])
  rw [eulerDegree_mk, InvertibleSheaf.eulerDegree_eq_finrank_sub, Scheme.genus_def]
  unfold O at a b
  omega

theorem genus_one_dual [IsNormalScheme X] (dual : CurveDuality k)
    (const : Function.Bijective (baseRingToGlobalSections k X)) (gen : Scheme.genus k X = 1) :
    DualizingAt k X 1 (𝟙_ X.Modules) := by
  obtain ⟨Ω, can⟩ := dual (X := X)
  have := Scheme.IsCurveOver.isNoetherian k X
  have (x : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (x : X)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ x.property
  let O := InvertibleSheaf.trivial X
  have := finiteDimensional_cohomology_of_isCurveOver k O.obj 1
  have d := can.degree
  rw [gen, finrank_cohomology_zero_trivial_eq_one_of_surjective k const.2,
    Nat.cast_one, sub_self, mul_zero] at d
  have pos := can.ranks O Ω (by rw [mk_trivial, one_mul])
  rw [Scheme.genus_def] at gen
  rw [finrank_cohomology_zero_eq_finrank_globalSections] at pos
  have : Nontrivial Γ(Ω.obj, ⊤) := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank k Γ(Ω.obj, ⊤) by rw [← pos, gen]; decide)
  obtain ⟨s, ne⟩ := exists_ne (0 : Γ(Ω.obj, ⊤))
  obtain ⟨e⟩ := mk_eq_one_iff.mp (degree_zero_section d s ne)
  exact can.iso e.symm

theorem constants_dvd_degree (L : LineBundleClass X) :
    (Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) : ℤ) ∣ eulerDegree k L := by
  obtain ⟨P, rfl⟩ := mk_surjective L
  rw [eulerDegree_mk, InvertibleSheaf.eulerDegree_eq_finrank_sub]
  have dv := finrank_cohomology_zero_trivial_dvd_finrank_cohomology k
    (isField_of_universallyClosed k (X ↘ Spec (.of k)))
  exact dvd_sub (dvd_sub (Int.natCast_dvd_natCast.mpr (dv _ _))
    (Int.natCast_dvd_natCast.mpr (dv _ _))) (dvd_sub (Int.natCast_dvd_natCast.mpr (dv _ _))
      (Int.natCast_dvd_natCast.mpr (dv _ _)))

end Surfaces.Eff
