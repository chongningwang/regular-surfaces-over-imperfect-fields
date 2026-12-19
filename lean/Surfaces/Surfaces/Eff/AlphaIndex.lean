/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlphaResolution

/-! # The index inequality on the regular model of an additive cover
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A : Model k} {p n e : ℕ}
  {T H D G : SchemeWeilDivisor A.X} {c : AlphaCover k p T}

namespace AlphaResolution

variable (r : AlphaResolution A c) {J : SchemeWeilDivisor r.R.Y}

theorem positive (pos : ∀ i, 0 < row A.regular i H)
    (rep : r.R.regular.line J = pullback r.map (A.regular.line H))
    (i : CodimensionOnePoint r.R.Y) (nc : ¬ IsClosed {r.R.σ (i : r.R.Y)}) :
    0 < row r.R.regular i J := by
  have := c.b.proper
  obtain ⟨⟨j, ij⟩, aff⟩ := strict_prime_over A.regular r.R.regular (c.b.Y ↘ Spec (.of c.b.F))
    (f := c.b.f) nc
  exact degree_positive A.regular r.R.regular H J rep ij (pos j)

theorem test (pt : PositiveEnd A) (nef : ∀ i, 0 ≤ row A.regular i T) :
    ∃ L, NegativeTest r.R.regular r.K L := by
  refine test_of_lift (c.b.ample A.regular) r.eff r.lift (fun i nc ↦ ?_)
  rw [← neg_pos, ← map_neg]
  apply r.positive (H := -(A.K - (p - 1) • T)) _ _ i nc
  · intro j
    rw [neg_sub, sub_eq_add_neg, map_add, map_nsmul]
    exact add_pos_of_nonneg_of_pos (smul_nonneg (Nat.zero_le _) (nef j)) (pt.anti j)
  rw [line_neg, line_neg, r.lift, pullback_inv, pullback_comp]

theorem big (pos : ∀ i, 0 < row A.regular i H)
    (rep : r.R.regular.line J = pullback r.map (A.regular.line H))
    {P : SchemeWeilDivisor r.R.Y} (mult : EffectiveMultiple r.R.regular J P e) :
    (∀ i, 0 ≤ row r.R.regular i J) ∧ 0 < r.R.regular.pairing J J := by
  have amp := c.b.ample A.regular
  have onEx (i : CodimensionOnePoint r.R.Y) (cl : IsClosed {r.R.σ (i : r.R.Y)}) :
      row r.R.regular i J = 0 :=
    (Exceptional.contracted (σ := r.R.σ) ⟨i, cl⟩).zero (by rw [pullback_comp]; exact rep)
  have off := r.positive pos rep
  have nef (i) : 0 ≤ row r.R.regular i J := by
    by_cases cl : IsClosed {r.R.σ (i : r.R.Y)}
    · exact (onEx i cl).ge
    exact (off i cl).le
  have outside : ¬ Exceptional.Supported r.R.σ P := by
    intro supp
    have zero := exceptional_zero r.R.regular amp supp mult.eff
      (fun i _ ↦ by rw [mult.degree]; exact mul_nonneg (by positivity) (nef i))
    obtain ⟨U, eff, ne, all⟩ := r.R.regular.positive_section
    apply ne
    apply exceptional_zero (σ := r.R.σ) r.R.regular amp _ eff (fun i _ ↦ (all i).le)
    intro i _
    by_contra nc
    have v := mult.degree i
    rw [zero, map_zero] at v
    exact (mul_pos (Int.natCast_pos.mpr mult.pos) (off i nc)).ne v
  unfold Exceptional.Supported at outside
  push Not at outside
  obtain ⟨i, hi, nc⟩ := outside
  have z : 0 < r.R.regular.pairing P J := by
    rw [expand_left]
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (mult.eff j) (nef j))
      ⟨i, hi, mul_pos ((mult.eff i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm) (off i nc)⟩
  rw [mult.multiple, LinearMap.smul_apply, nsmul_eq_mul] at z
  exact ⟨nef, pos_of_mul_pos_right z (by positivity)⟩

theorem relation (pos : ∀ i, 0 < row A.regular i H)
    (mult : EffectiveMultiple A.regular H D e) (eff : ∀ i, 0 ≤ G i)
    (src : A.regular.pairing (-(A.K - (p - 1) • T)) =
      n • A.regular.pairing H + A.regular.pairing G) :
    ∃ J P E, IndexRelation r.model J E n ∧ EffectiveMultiple r.model.regular J P e ∧
      r.R.regular.line J = pullback r.map (A.regular.line H) ∧
      (E = 0 → r.B = 0) := by
  have := r.R.regular.integral
  obtain ⟨J, rep⟩ := r.R.regular.line_surjective (pullback r.map (A.regular.line H))
  obtain ⟨P, pm⟩ := mult.pull A.regular r.R.regular r.map c.b.v r.square rep
  obtain ⟨F, fe, fr⟩ := pull_effective A.regular r.R.regular r.map eff
  obtain ⟨nef, big⟩ := r.big pos rep pm
  refine ⟨J, P, F + r.B, ⟨nef, big, fun i ↦ add_nonneg (fe i) (r.eff i), ?_⟩, pm, rep, ?_⟩
  · have z : A.regular.pairing (-(A.K - (p - 1) • T) - (n • H + G)) = 0 := by
      rw [map_sub, map_add, map_nsmul, src, sub_self]
    have l : r.R.regular.line (-(r.K + r.B) - (n • J + F)) =
        pullback r.map (A.regular.line (-(A.K - (p - 1) • T) - (n • H + G))) := by
      rw [line_sub, line_sub, line_neg, line_neg, r.R.regular.line_add (n • J) F,
        A.regular.line_add,
        line_nsmul, line_nsmul, r.lift, pullback_comp, rep, fr, div_eq_mul_inv, div_eq_mul_inv,
        pullback_mul, pullback_inv, pullback_inv, pullback_mul, pullback_pow]
    have eq := pairing_pull A.regular r.R.regular r.map c.b.v r.square z l
    rw [map_sub, sub_eq_zero, map_neg, map_add, map_add, map_nsmul] at eq
    change r.R.regular.pairing (-r.K) = n • r.R.regular.pairing J + r.R.regular.pairing (F + r.B)
    rw [map_neg, map_add, ← add_assoc, ← eq]
    abel
  intro zero
  ext i
  change r.B i = 0
  have z := DFunLike.congr_fun zero i
  rw [Finsupp.add_apply, Finsupp.zero_apply] at z
  have := fe i
  have := r.eff i
  omega

end AlphaResolution

end Surfaces.Eff
