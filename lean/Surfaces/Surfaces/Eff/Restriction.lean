/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Horizontal
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-! # Restriction of the canonical comparison to a horizontal component
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.IdealSheafData

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {μ : X ⟶ Y} {i j : CodimensionOnePoint X}
  {D K R E : SchemeWeilDivisor X}

theorem entry_zero_of_row (eff : ∀ j, 0 ≤ D j) (away : D i = 0)
    (zero : row h i D = 0) (hj : j ∈ D.support) : h.entry i j = 0 := by
  have nonneg (a) (ha : a ∈ D.support) : 0 ≤ D a * h.entry a i := by
    refine mul_nonneg (eff a) (h.entry_facts ?_).2
    rintro rfl
    exact Finsupp.mem_support_iff.mp ha away
  rw [row_eq_sum] at zero
  rw [h.entry_comm]
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nonneg).mp zero j hj)).resolve_left
    (Finsupp.mem_support_iff.mp hj)

theorem pullback_empty {Z : Scheme.{u}} (g : Z ⟶ X) {I : X.IdealSheafData}
    (eff : I.IsEffectiveCartier) (no : ¬ (g ⁻¹' I.support).Nonempty) :
    pullback g (mk eff.toInvertibleSheaf) = 1 := by
  have top : I.comap g = ⊤ := by
    rw [← support_eq_bot_iff, support_comap, ← TopologicalSpace.Closeds.coe_eq_empty]
    exact Set.not_nonempty_iff_eq_empty.mp no
  have hc : (I.comap g).IsEffectiveCartier := top.symm ▸ isEffectiveCartier_top _
  rw [eff.pullback_mk_toInvertibleSheaf hc]
  generalize I.comap g = J at *
  subst J
  exact mk_toInvertibleSheaf_top

theorem restrict_trivial (eff : ∀ j, 0 ≤ D j) (away : D i = 0) (zero : row h i D = 0) :
    pullback (prime i).subschemeι (h.line D) = 1 := by
  rw [← pullbackHom_apply]
  rw [line, map_prod]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have ne : i ≠ j := by
    rintro rfl
    exact Finsupp.mem_support_iff.mp hj away
  have e := entry_zero_of_row h eff away zero hj
  have empty := mt (h.entry_incidence ne).2.2.mpr (not_lt.mpr e.le)
  rw [map_zpow, map_inv]
  rw [pullbackHom_apply]
  rw [pullback_empty _ _ empty, inv_one, one_zpow]

/-- The class of the normal line on the possibly singular prime curve. -/
noncomputable abbrev normalLine (i : CodimensionOnePoint X) : LineBundleClass (prime i).subscheme :=
  pullback (prime i).subschemeι (h.line (primeDiv i))

theorem normal_degree (i : CodimensionOnePoint X) :
    let _ := curveOver k i
    eulerDegree k (normalLine h i) = h.entry i i := by
  intro _
  rw [← row_prime, row, h.pairing_eq_degree, intersectionNumber_def]

variable {h}

/-- When both extra effective parts have degree zero, only the excess
multiplicity of the horizontal component survives restriction. -/
theorem restrict_balance {b : ℤ} (s : Balance h μ K R E i b)
    (adj : pullback (prime i).subschemeι (h.line (K + primeDiv i)) = 1)
    (r : row h i R = 0) (e : row h i E = 0) :
    pullback (prime i).subschemeι (h.line (K + (b • primeDiv i + R + E))) =
      normalLine h i ^ (b - 1) := by
  have z : h.line ((b - 1) • primeDiv i) = h.line (primeDiv i) ^ (b - 1) := by
    generalize b - 1 = n
    cases n with
    | ofNat n => simpa using line_nsmul h (primeDiv i) n
    | negSucc n =>
      rw [Int.negSucc_eq, ← Nat.cast_succ, neg_smul, natCast_zsmul, zpow_neg, zpow_natCast,
        ← line_nsmul]
      apply eq_inv_of_mul_eq_one_left
      rw [← h.line_add, neg_add_cancel, h.line_zero]
  rw [show K + (b • primeDiv i + R + E) = K + primeDiv i +
      (b - 1) • primeDiv i + R + E by rw [sub_smul, one_smul]; abel]
  rw [h.line_add, h.line_add, h.line_add, z, pullback_mul, pullback_mul, pullback_mul, adj,
    restrict_trivial h s.residual.effective s.rest r, restrict_trivial h s.effective s.away e,
    one_mul, mul_one, mul_one, pullback_zpow]

end Surfaces.Eff
