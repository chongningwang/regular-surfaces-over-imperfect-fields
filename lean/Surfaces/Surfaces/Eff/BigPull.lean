/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlphaIndex
public import Surfaces.Eff.NefVanishing
public import Surfaces.Eff.RulingBase

/-! # Big nef divisors after normalization and resolution

A big nef class has a multiple equal to a positive divisor plus an effective
divisor. Pulling that decomposition to the regular model of the cover retains
positive square. Every contraction to a curve sees positive fiber degree.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A : Model k} {p : ℕ}
  {T H U : SchemeWeilDivisor A.X} {c : AlphaCover k p T}

namespace AlphaResolution

variable (r : AlphaResolution A c) {J : SchemeWeilDivisor r.R.Y}

theorem nef (nonneg : ∀ i, 0 ≤ row A.regular i H)
    (rep : r.R.regular.line J = pullback r.map (A.regular.line H)) :
    ∀ i, 0 ≤ row r.R.regular i J := by
  have := A.regular.proper
  have := r.R.regular.proper
  rw [← nef_rows, rep, ← pullback_inv]
  exact ((nef_rows A.regular).mpr nonneg).pull r.map c.b.v r.square

theorem big_nef (test : NegativeTest A.regular A.K U) (nonneg : ∀ i, 0 ≤ row A.regular i H)
    (high : 0 < A.regular.pairing H H)
    (rep : r.R.regular.line J = pullback r.map (A.regular.line H)) :
    0 < r.R.regular.pairing J J ∧ ∀ b : CurveBase c.b.F r.R.Y, 0 < fiberDegree b.g J := by
  have := r.R.regular.integral
  have pos := test.nef_positive A.serre nonneg (fun z ↦ by
    rw [z, LinearMap.zero_apply] at high; omega)
  obtain ⟨m, D, eff, eq⟩ := (test.twisted_effective A.serre high pos U).exists
  obtain ⟨P, pe, pr⟩ := pull_effective A.regular r.R.regular r.map test.effective
  obtain ⟨E, ee, er⟩ := pull_effective A.regular r.R.regular r.map eff
  have mult : EffectiveMultiple r.R.regular P P 1 := ⟨by decide, pe, by rw [one_smul]⟩
  obtain ⟨pn, pb⟩ := r.big test.positive pr mult
  have lift : r.R.regular.line (m • J) = r.R.regular.line (P + E) := by
    rw [r.R.regular.line_add, pr, er, eq, line_nsmul, rep, ← pullback_mul,
      ← A.regular.line_add, add_sub_cancel, line_nsmul, pullback_pow]
  have cmp (B) (good : ∀ i, 0 ≤ row r.R.regular i B) :
      r.R.regular.pairing P B ≤ m * r.R.regular.pairing J B := by
      rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, r.R.regular.pairing_congr lift,
        map_add, LinearMap.add_apply]
      exact le_add_of_nonneg_right (pair_nonneg r.R.regular ee good)
  have nn := r.nef nonneg rep
  have jp : 0 < r.R.regular.pairing J P :=
    pos_of_mul_pos_right (pb.trans_le (cmp P pn)) (Int.natCast_nonneg _)
  rw [r.R.regular.pairing_comm] at jp
  refine ⟨pos_of_mul_pos_right (jp.trans_le (cmp J nn)) (Int.natCast_nonneg _), fun b ↦ ?_⟩
  obtain ⟨F, M, line, nz, f⟩ := b.full r.R.regular
  have nf (i) : 0 ≤ row r.R.regular i F := by
    rw [row, f.projection, fiberDegree_prime]
    exact mul_nonneg (Int.natCast_nonneg _) f.positive.le
  have outside : ¬ Exceptional.Supported r.R.σ F :=
    fun supp ↦ nz (exceptional_zero r.R.regular (c.b.ample A.regular) supp f.effective
      (fun i _ ↦ nf i))
  unfold Exceptional.Supported at outside
  push Not at outside
  obtain ⟨i, hi, nc⟩ := outside
  have fg : 0 < r.R.regular.pairing F P := by
    rw [expand_left]
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (f.effective j) (pn j))
      ⟨i, hi, mul_pos ((f.effective i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm)
        (r.positive test.positive pr i nc)⟩
  rw [r.R.regular.pairing_comm] at fg
  have a := pos_of_mul_pos_right (fg.trans_le (cmp F nf)) (Int.natCast_nonneg m)
  rw [f.projection] at a
  exact pos_of_mul_pos_left a f.positive.le

end AlphaResolution

end Surfaces.Eff
