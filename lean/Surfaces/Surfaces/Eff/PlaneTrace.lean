/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PlaneVanishing
public import Surfaces.Eff.TracePowers
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-! # The dualizing trace on the projective plane -/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Surfaces.Red Scheme.Modules TauCeti.SymmetricAlgebra

open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.CanonicalExistence

universe u

variable (k : Type u) [Field k]

abbrev twist (n : ℤ) : InvertibleSheaf (plane k) :=
  ⟨Proj.twistingSheaf (grading k) n, inferInstance⟩

theorem twist_class (n : ℤ) : mk (twist k n) = mk (twist k 1) ^ n :=
  Proj.lineBundleClass_twistingSheaf_eq_zpow (coord k) (degree k) (covers k) n

theorem plane_generators (x : plane k) :
    ∃ s : Γ((twist k 1).obj, ⊤), x ∈ (twist k 1).obj.nonvanishingLocus s ∧
      IsAffineOpen ((twist k 1).obj.nonvanishingLocus s) := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp ((covers k).ge (show x ∈ ⊤ from trivial))
  have e := Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
    (coord k) (degree k) (covers k) 1 ⟨_, degree k i⟩
  refine ⟨_, e.ge hi, ?_⟩
  exact e.symm ▸ affine k i

theorem plane_ranks (j : ℕ) :
    Module.finrank k (Cohomology (twist k (-3 - (j : ℤ))).obj 2) =
      Module.finrank k (Cohomology (twist k j).obj 0) := by
  obtain ⟨e⟩ := plane_twists k j
  let a := homogeneousSubmoduleLinearEquivTwistingSheafTop j (Pi.basisFun k Index.{u})
  have := plane_proper k
  have finite := finite_cohomology_of_isProjectiveOver k (twist k j).obj 0
  let z := cohomologyZeroBaseLinearEquiv k (plane k) (twist k j).obj
  have := Module.Finite.of_surjective z.toLinearMap z.surjective
  have := Module.Finite.of_injective a.toLinearMap a.injective
  rw [finrank_cohomology_zero_eq_finrank_globalSections]
  exact e.finrank_eq.trans (Subspace.dual_finrank_eq.trans a.finrank_eq)

/-- On sufficiently negative powers, the pairing defined by any nonzero trace
is injective by vanishing on divisors and surjective by the twist ranks. -/
theorem plane_perfect (tr : Cohomology (omega k) 2 →ₗ[k] k) (ne : tr ≠ 0) (j : ℕ) :
    Function.Bijective (fun b : (Ample.power (twist k 1) (j + 3)).dual.obj ⟶ omega k ↦
      tr.comp (cohomologyMapBaseLinear k (plane k) b 2)) := by
  let L := (Ample.power (twist k 1) (j + 3)).dual
  have eq : mk L = mk (twist k (-3 - (j : ℤ))) := by
    rw [twist_class]
    unfold L
    rw [← inv_mk, Ample.power_mk, ← zpow_natCast, ← zpow_neg]
    congr 1
    omega
  have prod : mk L * mk (twist k j) = mk (twist k (-3)) := by
    rw [eq, twist_class k (-3 - (j : ℤ)), twist_class k j, twist_class k (-3),
      ← zpow_add, sub_add_cancel]
  obtain ⟨e⟩ := mk_eq_mk_iff.mp eq
  have := plane_proper k
  have := finite_cohomology_of_isProjectiveOver k L.obj 2
  have := finite_cohomology_of_isProjectiveOver k (twist k j).obj 0
  exact TopTrace.perfect_line L (twist k j) (twist k (-3)) tr ne prod
    (TopTrace.surjective k L (twist k (-3)) (fun I _ ↦ plane_restriction k _ I))
    ((cohomologyBaseLinearEquivOfIso k e 2).finrank_eq.trans (plane_ranks k j))

/-- CE3. The trace on the plane represents the dual of second cohomology. -/
theorem plane_dualizing : DualizingAt k (plane k) 2 (omega k) := by
  obtain ⟨e⟩ := plane_top k
  have ne : e.toLinearMap ≠ 0 := by
    intro z
    obtain ⟨x, h⟩ := e.surjective 1
    exact one_ne_zero (h.symm.trans (DFunLike.congr_fun z x))
  exact TraceExtension.of_cofinal_powers e.toLinearMap (twist k 1) (plane_generators k)
    (fun b ↦ ⟨b + 3, by omega, plane_perfect k _ ne b⟩) (plane_onto k)

/-- After CE2 and CE3 only the affine dual modules remain. -/
theorem canonical_iff_projectionDuals : CanonicalExists k ↔ ProjectionDuals k :=
  canonical_iff_duals k (plane_dualizing k)

theorem geometry_iff_projectionDuals :
    SurfaceGeometry k ↔ SurfaceResolution k ∧ ProjectionDuals k ∧ BoundedBlowdowns k :=
  geometry_iff_duals k (plane_dualizing k)

end Surfaces.Eff.CanonicalExistence
