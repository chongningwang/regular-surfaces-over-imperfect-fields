/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.RingTheory.ReesAlgebra.Grading
public import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap

/-! # The affine blowup of a two-generated ideal embeds into the projective line -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry reesAlgebra

namespace Surfaces.Eff.PointBlowup

universe u

variable {R : Type u} [CommRing R] {I : Ideal R}

theorem embedding {s : Fin 2 → R} (hs : Ideal.span (Set.range s) = I) :
    ∃ e : Proj (grade I) ⟶ projectiveLine R, IsClosedImmersion e ∧
      e ≫ projectiveLine R ↘ Spec (.of R) = Proj.toSpecCoeff (grade I) := by
  let v (i : Fin 2) : grade I 1 :=
    ⟨_, monomialDegreeOne_mem_grade (hs ▸ Ideal.subset_span ⟨i, rfl⟩ : s i ∈ I)⟩
  let l := Fintype.linearCombination R v
  let p := _root_.SymmetricAlgebra.gradedLift R (grade I) l
  have surj : Function.Surjective p := by
    apply _root_.SymmetricAlgebra.gradedLift_surjective
    apply top_unique
    rw [← adjoin_grade_one_eq_top I]
    apply Algebra.adjoin_mono
    intro f hf
    obtain ⟨r, hr, eq⟩ := mem_grade_iff.mp hf
    rw [pow_one, ← hs] at hr
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hr
    refine ⟨a, Subtype.ext ?_⟩
    rw [← eq, ← ha]
    simp only [l, Fintype.linearCombination_apply, Fin.sum_univ_two, Submodule.coe_add,
      Submodule.coe_smul_of_tower, Subalgebra.coe_add, Subalgebra.coe_smul, v,
      coe_monomialDegreeOne, map_add, map_smul]
  have h := HomogeneousIdeal.irrelevant_le_map_of_surjective _ surj
  refine ⟨Proj.map p h, Proj.isClosedImmersion_map _ _ surj, ?_⟩
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  simpa only [TauCeti.SymmetricAlgebra.projToSpec_def, Proj.toSpecCoeff_def] using
    Proj.map_toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) p h
      (by intro r; simp [p])

end Surfaces.Eff.PointBlowup
