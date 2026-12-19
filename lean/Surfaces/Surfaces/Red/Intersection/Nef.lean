/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Projection

/-! # Nonnegativity of the anticanonical square by ample perturbation -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {K : SchemeWeilDivisor X} {ω : InvertibleSheaf X}

/-- The test on prime curves extends to every effective Weil divisor. -/
theorem antiNef_effective (rep : h.line K = LineBundleClass.mk ω)
    (nef : TestDegrees k X ω (· ≤ 0)) (D : SchemeWeilDivisor X) (eff : ∀ i, 0 ≤ D i) :
    h.pairing D K ≤ 0 := by
  have nonpos (i : CodimensionOnePoint X) : h.pairing (Finsupp.single i 1) K ≤ 0 := by
    let _ := curveOver k i
    rw [h.pairing_eq_degree, rep]
    exact (testDegrees_iff_intersection k _ _).mp nef _ (prime i).subschemeι rfl (h.curveDim i)
  have eq : D = ∑ i ∈ D.support, D i • Finsupp.single i (1 : ℤ) := by
    simp only [Finsupp.smul_single, Int.zsmul_eq_mul, mul_one]
    exact (Finsupp.sum_single D).symm
  rw [eq]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (eff i) (nonpos i)

/-- The part of ample perturbation needed for the square. A positive multiple
of H - nK has an effective representative for each n. Only its pairing with K
is used, so numerical equivalence suffices. -/
def EffectivePerturbations (K : SchemeWeilDivisor X) : Prop :=
  ∃ H : SchemeWeilDivisor X, ∀ n : ℕ, ∃ (m : ℕ) (D : SchemeWeilDivisor X),
    0 < m ∧ (∀ i, 0 ≤ D i) ∧ h.pairing D K = h.pairing (m • (H - n • K)) K

theorem square_nonneg (rep : h.line K = LineBundleClass.mk ω)
    (nef : TestDegrees k X ω (· ≤ 0)) (perturb : h.EffectivePerturbations K) :
    0 ≤ h.pairing K K := by
  obtain ⟨H, eff⟩ := perturb
  let n := (-(h.pairing H K)).toNat + 1
  obtain ⟨m, D, hm, he, eq⟩ := eff n
  have bound := h.antiNef_effective rep nef D he
  rw [eq, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, map_sub,
    LinearMap.sub_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at bound
  by_contra! neg
  have bad := mul_le_mul_of_nonneg_left (show h.pairing K K ≤ -1 by omega)
    (Int.natCast_nonneg n)
  have pos : 0 < h.pairing H K - n * h.pairing K K := by
    unfold n at *
    omega
  exact (mul_pos (by exact_mod_cast hm : (0 : ℤ) < m) pos).not_ge bound

end Surfaces.Red.RegularSurface
