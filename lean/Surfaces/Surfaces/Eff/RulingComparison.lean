/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BigPull

/-! # The degree comparison on the cover

Two nef classes of equal positive fiber degree occur in the negative
canonical class, one with a positive integral multiplicity. Both degrees
and this multiplicity must be one. The index inequality then forces a
section of negative adjunction.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  {h : RegularSurface k Y} {K E J H : SchemeWeilDivisor Y} {L : LineBundleClass Y}

theorem NegativeRuling.low_section (r : NegativeRuling k Y K) (th : h.SerreTheory K)
    (nef : ∀ i, 0 ≤ row h i J) (nonneg : ∀ i, 0 ≤ row h i H)
    (big : 0 < h.pairing H H) (one : fiberDegree r.g H = 1) (same : fiberDegree r.g J = 1)
    (eff : ∀ i, 0 ≤ E i) (vert : fiberDegree r.g E = 0)
    (eq : h.line (K + E) = h.line (-(J + H))) (num : NumTrivial k Y L) : L = 1 := by
  obtain ⟨T, t⟩ := r.test h
  have pos : 0 < h.pairing (J + H) (J + H) := by
    have nn : 0 ≤ h.pairing H J := by
      by_cases zero : h.pairing J = 0
      · rw [h.pairing_comm, zero, LinearMap.zero_apply]
      have gt := t.nef_positive th nonneg (fun z ↦ by rw [z, LinearMap.zero_apply] at big; omega)
      exact (t.big_nef_pair th big gt nef zero).le
    have := t.nef_square th nef
    simp only [map_add, LinearMap.add_apply, h.pairing_comm J H]
    omega
  obtain ⟨i, hi⟩ := r.section_exists th one
  obtain ⟨F, _, -, f⟩ := r.full h
  have z : fiberDegree r.g ((2 : ℤ) • primeDiv i - (J + H)) = 0 := by
    rw [map_sub, map_add, map_zsmul, same, one, fiberDegree_prime, hi]
    norm_num
  have le := f.nonpositive t th r.negative z
  have away := coeff_zero_of_vertical eff vert
    (hi.symm ▸ Nat.one_pos : 0 < horizontalDegree (onPrime r.g i))
  have nn := away_nonneg h eff away
  have bal : row h i K + row h i E = -row h i (J + H) := by
    rw [← map_add, row, h.pairing_comm, h.pairing_congr eq, map_neg, LinearMap.neg_apply,
      h.pairing_comm]
  have id (D) : h.pairing ((2 : ℤ) • primeDiv i - (J + H)) D =
      2 * row h i D - h.pairing (J + H) D := by
    rw [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  rw [id, map_sub, map_zsmul, row_prime, map_sub, map_zsmul,
    h.pairing_comm (J + H) (primeDiv i), smul_eq_mul, smul_eq_mul] at le
  change 2 * (2 * h.entry i i - row h i (J + H)) -
    (2 * row h i (J + H) - h.pairing (J + H) (J + H)) ≤ 0 at le
  by_contra ne
  have := th.adjunction i
  have := r.section_lower th num ne hi
  omega

theorem CurveBase.comparison (b : CurveBase k Y) (th : h.SerreTheory K)
    (nef : ∀ i, 0 ≤ row h i J) (nonneg : ∀ i, 0 ≤ row h i H)
    (big : 0 < h.pairing H H) (pos : 0 < fiberDegree b.g H)
    (same : fiberDegree b.g J = fiberDegree b.g H) (eff : ∀ i, 0 ≤ E i)
    {n : ℕ} (hn : 0 < n) (eq : h.line (K + E) = h.line (-(J + n • H))) :
    n = 1 ∧ ∀ M, NumTrivial k Y M → M = 1 := by
  obtain ⟨F, M, rep, _, f⟩ := b.full h
  have rel := equal_fiberDegree h b.base rep f.positive eq
  rw [map_add, map_neg, map_add, map_nsmul, nsmul_eq_mul, same] at rel
  have low := fiberDegree_nonneg b.g eff
  have aux := le_mul_of_one_le_right (Int.natCast_nonneg n) (show 1 ≤ fiberDegree b.g H from pos)
  have neg : fiberDegree b.g K < 0 := by omega
  let r := b.ruling neg
  have d : fiberDegree b.g K = -2 := r.degree th
  have first : n = 1 := by omega
  have one : fiberDegree b.g H = 1 := by
    rw [first, Nat.cast_one, one_mul] at rel
    omega
  rw [first, one_smul] at eq
  exact ⟨first, fun _ num ↦ r.low_section th nef nonneg big one (same.trans one) eff
    (show fiberDegree b.g E = 0 by omega) eq num⟩

end Surfaces.Eff
