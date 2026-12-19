/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NegativeRuling

/-! # Negative adjunction for arbitrary effective vertical cycles

Cut the cycle by a closed fiber coefficientwise. The remainder is
orthogonal to the full fiber and has nonpositive intersection with the
part removed. Induct on the positive degree of the cycle.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K D F : SchemeWeilDivisor X}

theorem overlap_nonpositive (h : RegularSurface k X)
    (flat : ∀ i ∈ D.support, row h i F = 0)
    (pos : ∀ i, 0 ≤ F i) :
    h.pairing (D - D ⊓ F) (D ⊓ F) ≤ 0 := by
  rw [expand_left]
  apply Finset.sum_nonpos
  intro i hi
  have le := (show D ⊓ F ≤ D from inf_le_left) i
  apply mul_nonpos_of_nonneg_of_nonpos (by rw [Finsupp.sub_apply]; exact sub_nonneg.mpr le)
  have gt : F i < D i := by
    by_contra! low
    apply Finsupp.mem_support_iff.mp hi
    rw [Finsupp.sub_apply, Finsupp.inf_apply, inf_eq_left.mpr low, sub_self]
  have z := flat i (Finsupp.mem_support_iff.mpr ((pos i).trans_lt gt).ne')
  have aux := away_nonneg h (A := F - D ⊓ F) (fun j ↦ sub_nonneg.mpr
    ((show D ⊓ F ≤ F from inf_le_right) j)) (i := i)
      (by rw [Finsupp.sub_apply, Finsupp.inf_apply, inf_eq_right.mpr gt.le, sub_self])
  rwa [map_sub, z, zero_sub, neg_nonneg] at aux

namespace NegativeRuling

variable (r : NegativeRuling k X K) (th : h.SerreTheory K)

include r th

theorem vertical_negative (eff : ∀ i, 0 ≤ D i) (ne : D ≠ 0)
    (vert : ∀ i ∈ D.support, IsClosed {r.g (i : X)}) :
    h.pairing D (K + D) < 0 := by
  obtain ⟨H, -, -, ample⟩ := h.positive_section
  let w (D : SchemeWeilDivisor X) := (h.pairing D H).toNat
  induction e : w D using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ne
    have cl := vert i hi
    obtain ⟨F, M, rep, deg, pos, supp, linked, -⟩ := closed_fiber h cl (r.connected _ cl)
    have flat (j) (hj : j ∈ F.support) : row h j F = 0 :=
      flat_vertical h r.base (((supp j).mp hj).symm ▸ cl) rep
    have neg : h.pairing F K < 0 := by
      have nz := (r.B ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed cl
      rw [h.pairing_comm, fiber_pairing h r.base rep, deg]
      exact mul_neg_of_neg_of_pos r.negative (Int.natCast_pos.mpr (Nat.pos_of_ne_zero nz))
    let P := D ⊓ F
    let R := D - P
    have pe (j) : 0 ≤ P j := le_inf (eff j) (pos j)
    have pn : P ≠ 0 := by
      have gt : 0 < P i := lt_min ((eff i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm)
        ((pos i).lt_of_ne (Finsupp.mem_support_iff.mp ((supp i).mpr rfl)).symm)
      exact fun z ↦ gt.ne' (DFunLike.congr_fun z i)
    have sub : P ≤ D := inf_le_left
    have re (j) : 0 ≤ R j := sub_nonneg.mpr (sub j)
    have low := linked.subcycle_negative th pos flat neg pe pn inf_le_right
    have bound : h.pairing R (K + R) ≤ 0 := by
      by_cases z : R = 0
      · rw [z, map_zero, LinearMap.zero_apply]
      have less : w R < n := by
        have a := pair_pos h pe pn ample
        have b := pair_pos h re z ample
        rw [← e]
        unfold w R
        rw [map_sub, LinearMap.sub_apply]
        unfold R at b
        rw [map_sub, LinearMap.sub_apply] at b
        omega
      have sub' : R ≤ D := sub_le_self _ (Finsupp.le_def.mpr pe)
      exact (ih _ less re z (fun j hj ↦ vert j (support_le re sub' hj)) rfl).le
    have cross : h.pairing R P ≤ 0 :=
      overlap_nonpositive h (fun j hj ↦ flat_vertical h r.base (vert j hj) rep) pos
    have decomp : D = R + P := (sub_add_cancel D P).symm
    rw [decomp]
    simp only [map_add, LinearMap.add_apply, h.pairing_comm P R] at low bound ⊢
    omega

theorem vertical_adjunction (eff : ∀ i, 0 ≤ D i) (ne : D ≠ 0)
    (deg : fiberDegree r.g D = 0) : h.pairing D (K + D) < 0 :=
  r.vertical_negative th eff ne fun _ hi ↦ closed_of_fiberDegree_zero h r.base r.ample eff deg hi

end NegativeRuling

end Surfaces.Eff
