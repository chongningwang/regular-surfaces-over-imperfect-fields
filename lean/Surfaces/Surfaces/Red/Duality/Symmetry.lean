/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Slopes

/-! # Euler symmetry and the middle Serre rank identity -/

public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {ω : InvertibleSheaf X} {K : SchemeWeilDivisor X}

/-- The difference between the Euler characteristics at D and K-D is affine linear. -/
def defect (K : SchemeWeilDivisor X) : SchemeWeilDivisor X →+ ℤ where
  toFun D := chi k (h.line D) - chi k (h.line (K - D)) -
    (chi k (h.line 0) - chi k (h.line K))
  map_zero' := by simp
  map_add' D E := by
    have f := h.chi_pairing h.cohomologyBounds D E
    have g := h.chi_pairing h.cohomologyBounds (-D) (K - E)
    have j := h.chi_pairing h.cohomologyBounds (-D) K
    rw [show -D + (K - E) = K - (D + E) by abel, map_sub, LinearMap.sub_apply,
      map_neg, map_neg] at g
    rw [neg_add_eq_sub, map_neg] at j
    rw [h.line_zero]
    omega

theorem chi_difference (can : IsCanonical k X ω) (rep : h.line K = LineBundleClass.mk ω)
    (D : SchemeWeilDivisor X) :
    chi k (h.line D) - chi k (h.line (K - D)) = h.middle (K - D) - h.middle D := by
  obtain ⟨L, eL⟩ := mk_surjective (h.line D)
  obtain ⟨M, eM⟩ := mk_surjective (h.line (K - D))
  have eq : LineBundleClass.mk L * LineBundleClass.mk M = LineBundleClass.mk ω := by
    rw [eL, eM, ← h.line_add, add_sub_cancel, rep]
  have l := Trace.ranks L M h can eq
  have m := Trace.ranks M L h can ((mul_comm _ _).trans eq)
  rw [h.middle_eq M eM, h.middle_eq L eL, ← eL, ← eM]
  simp only [chi, eulerCharBelow_mk, Scheme.Modules.eulerCharBelow_succ,
    Scheme.Modules.eulerCharBelow_zero, l, m]
  ring

theorem middle_nonneg (D : SchemeWeilDivisor X) : 0 ≤ h.middle D := by
  obtain ⟨L, eq⟩ := mk_surjective (h.line D)
  rw [h.middle_eq L eq]
  exact Int.natCast_nonneg _

theorem defect_pos (can : IsCanonical k X ω) (rep : h.line K = LineBundleClass.mk ω)
    (A : SchemeWeilDivisor X) (eff : ∀ t, 0 ≤ A t) (pos : ∀ t, 0 < row h t A) :
    h.defect K A = 0 := by
  obtain ⟨c, hc⟩ := h.middle_bound eff pos 0
  obtain ⟨d, hd⟩ := h.middle_bound eff pos K
  let e := chi k (h.line 0) - chi k (h.line K)
  obtain ⟨n, hn, hn', nc, nd⟩ := (hc.and (hd.and
    ((eventually_ge_atTop (c + e + 1).toNat).and
      (eventually_ge_atTop (d - e + 1).toNat)))).exists
  rw [zero_add] at hn
  have eq : h.middle (K - n • A) - h.middle (n • A) - e = (n : ℤ) * h.defect K A := by
    rw [← nsmul_eq_mul, ← map_nsmul, ← h.chi_difference can rep]
    rfl
  have hn₁ := h.middle_nonneg (K - n • A)
  have hn₂ := h.middle_nonneg (n • A)
  rcases lt_trichotomy (h.defect K A) 0 with neg | zero | pos'
  · have := mul_le_mul_of_nonneg_left (show h.defect K A ≤ -1 by omega) (Int.natCast_nonneg n)
    omega
  · exact zero
  · have := le_mul_of_one_le_right (Int.natCast_nonneg n) (show 1 ≤ h.defect K A from pos')
    omega

/-- Adding a large multiple of a positive section makes any prime divisor positive
on every curve. Additivity then forces the defect to vanish on every divisor. -/
theorem defect_zero (can : IsCanonical k X ω) (rep : h.line K = LineBundleClass.mk ω)
    (D : SchemeWeilDivisor X) : h.defect K D = 0 := by
  classical
  obtain ⟨H, eff, -, pos⟩ := h.positive_section
  have zero := h.defect_pos can rep H eff pos
  have prime_zero (t : CodimensionOnePoint X) : h.defect K (Finsupp.single t 1) = 0 := by
    let T : SchemeWeilDivisor X := Finsupp.single t 1
    let n := (-h.entry t t).toNat + 1
    have eff' (i) : 0 ≤ (n • H + T) i := by
      rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
      refine add_nonneg (mul_nonneg (Int.natCast_nonneg _) (eff i)) ?_
      by_cases hi : i = t <;> simp [T, hi]
    have pos' (i) : 0 < row h i (n • H + T) := by
      rw [map_add, map_nsmul, nsmul_eq_mul]
      have low := le_mul_of_one_le_right (Int.natCast_nonneg n) (show 1 ≤ row h i H from pos i)
      have eq : row h i T = h.entry i t := by
        unfold T
        rw [row, h.pairing_single, one_mul, one_mul]
      rw [eq]
      by_cases hi : i = t
      · subst i
        omega
      · have := (h.entry_facts hi).2
        omega
    have z := h.defect_pos can rep _ eff' pos'
    rw [map_add, map_nsmul, zero, smul_zero, zero_add] at z
    exact z
  induction D using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add D E ih jh => rw [map_add, ih, jh, add_zero]
  | single t n =>
    have eq : (Finsupp.single t n : SchemeWeilDivisor X) = n • Finsupp.single t 1 := by
      simp [Finsupp.smul_single]
    rw [eq, map_zsmul, prime_zero, smul_zero]

theorem middle_dual (can : IsCanonical k X ω) (rep : h.line K = LineBundleClass.mk ω)
    (D : SchemeWeilDivisor X) : h.middle D = h.middle (K - D) := by
  have z (B) : chi k (h.line B) - chi k (h.line (K - B)) -
      (chi k (h.line 0) - chi k (h.line K)) = 0 := h.defect_zero can rep B
  have zk := z K
  rw [sub_self] at zk
  have zd := z D
  have := h.chi_difference can rep D
  omega

/-- The canonical trace suffices for Serre rank duality in all three surface degrees. -/
theorem serreTheory (can : IsCanonical k X ω) (rep : h.line K = LineBundleClass.mk ω) :
    h.SerreTheory K := by
  refine ⟨h.cohomologyBounds.finite, ?_⟩
  intro L M eq i hi
  have pair := eq.trans rep
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
  · exact (Trace.ranks M L h can ((mul_comm _ _).trans pair)).symm
  · obtain ⟨D, hd⟩ := h.line_surjective (LineBundleClass.mk L)
    have hm : LineBundleClass.mk M = h.line (K - D) := by
      apply mul_left_cancel (a := LineBundleClass.mk L)
      rw [eq, ← hd, ← h.line_add, add_sub_cancel]
    have v := h.middle_dual can rep D
    rw [h.middle_eq L hd.symm, h.middle_eq M hm] at v
    exact Int.ofNat_inj.mp v
  · exact Trace.ranks L M h can pair

include h in
/-- Rank duality stated without choosing a divisor for the canonical bundle. -/
theorem serreRanks (can : IsCanonical k X ω) : SerreRanks k (LineBundleClass.mk ω) := by
  obtain ⟨K, rep⟩ := h.line_surjective (LineBundleClass.mk ω)
  rw [← rep]
  exact (h.serreTheory can rep).dual

end Surfaces.Red.RegularSurface
