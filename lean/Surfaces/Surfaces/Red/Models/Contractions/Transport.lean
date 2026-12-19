/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.Endpoint

/-! # Transport of the anticanonical relation through a sequence of blowdowns -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Model

open RegularSurface

universe u

variable {k : Type u} [Field k] {A B : Model k} {p : ℕ}

/-- The numerical consequences of the corrected formula on the resolution.
The nonzero effective moving divisor intersects every prime nonnegatively. -/
@[expose] def Correction (A : Model k) (p : ℕ) : Prop :=
  ∃ M F : SchemeWeilDivisor A.X, (∀ i, 0 ≤ M i) ∧ M ≠ 0 ∧
    (∀ i, 0 ≤ row A.regular i M) ∧ (∀ i, 0 ≤ F i) ∧
    A.regular.pairing (-A.K) = A.regular.pairing ((p - 1) • M + F)

/-- Nefness tested on all prime divisors of the model. -/
@[expose] def AntiNef (A : Model k) : Prop := ∀ i, 0 ≤ row A.regular i (-A.K)

theorem antiNef_of_degrees {ω : InvertibleSheaf A.X}
    (rep : A.regular.line A.K = LineBundleClass.mk ω)
    (nef : TestDegrees k A.X ω (· ≤ 0)) : A.AntiNef := by
  intro i
  let _ := curveOver k i
  rw [row, map_neg, neg_nonneg, A.regular.pairing_eq_degree, rep]
  exact (testDegrees_iff_intersection k _ _).mp nef _ (prime i).subschemeι rfl
    (A.regular.curveDim i)

namespace Step

variable (s : Step A B)

theorem push_ne {M : SchemeWeilDivisor A.X} (eff : ∀ i, 0 ≤ M i) (ne : M ≠ 0)
    (nef : ∀ i, 0 ≤ row A.regular i M) : s.data.push M ≠ 0 := by
  intro z
  have eq : M = Finsupp.single s.data.e (M s.data.e) := by
    apply DFunLike.ext
    intro i
    rcases s.data.cover i with rfl | ⟨t, rfl⟩
    · simp
    rw [Finsupp.single_eq_of_ne (s.data.separate t)]
    exact DFunLike.congr_fun z t
  have pos : 0 < M s.data.e := lt_of_le_of_ne (eff _) fun e ↦
    ne (by simpa [← e] using eq)
  have nn := nef s.data.e
  unfold row at nn
  rw [eq, pairing_single, one_mul, exceptional_self A.regular _ s.data.first] at nn
  exact (mul_neg_of_pos_of_neg pos (neg_neg_of_pos (A.regular.weight_positive _))).not_ge nn

theorem push_nef {M : SchemeWeilDivisor A.X} (nef : ∀ i, 0 ≤ row A.regular i M)
    (t : CodimensionOnePoint B.X) : 0 ≤ row B.regular t (s.data.push M) := by
  obtain ⟨a, rep⟩ := s.data.total t
  have nn : 0 ≤ a := by
    have orth := s.data.contracted.zero rep
    unfold row at orth
    rw [map_add, pairing_single, pairing_single, one_mul, one_mul, one_mul,
      exceptional_self A.regular _ s.data.first] at orth
    have pos := A.regular.weight_positive s.data.e
    have := (A.regular.entry_facts (s.data.separate t).symm).2
    by_contra! neg
    have := mul_pos_of_neg_of_neg neg (neg_neg_of_pos pos)
    linarith
  unfold row
  rw [pairing_comm, ← s.data.projection _ rep, map_add,
    A.regular.pairing_comm M, A.regular.pairing_comm M]
  refine add_nonneg (nef _) ?_
  rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  exact mul_nonneg nn (nef _)

theorem anticanonical :
    B.regular.pairing (-B.K) = B.regular.pairing (s.data.push (-A.K)) := by
  obtain ⟨L, rep, im⟩ := s.data.lift B.K
  obtain ⟨a, can⟩ := s.canonical L rep
  apply DFunLike.ext
  intro T
  obtain ⟨D, pull, _⟩ := s.data.lift T
  rw [← s.data.projection _ pull, map_neg, map_neg,
    LinearMap.neg_apply, LinearMap.neg_apply, A.regular.pairing_congr can,
    map_add, LinearMap.add_apply, s.data.projection _ pull, s.data.projection _ pull,
    im, s.data.erase, map_zero, LinearMap.zero_apply, add_zero]

include s in
theorem antiNef (nef : A.AntiNef) : B.AntiNef := by
  intro t
  rw [row, pairing_comm, s.anticanonical, pairing_comm]
  exact s.push_nef nef t

include s in
theorem increase : A.square < B.square :=
  (s.data.step A.serre s.canonical (.refl _)).2

include s in
theorem preserve (c : A.Correction p) : B.Correction p := by
  obtain ⟨M, F, eff, ne, nef, fixed, eq⟩ := c
  refine ⟨s.data.push M, s.data.push F, fun t ↦ eff (s.data.strict t),
    s.push_ne eff ne nef, s.push_nef nef, fun t ↦ fixed (s.data.strict t), ?_⟩
  rw [s.anticanonical, ← map_nsmul, ← map_add]
  apply DFunLike.ext
  intro T
  obtain ⟨D, pull, _⟩ := s.data.lift T
  rw [← s.data.projection _ pull, ← s.data.projection _ pull, eq]

end Step

theorem run_nef (run : A.Reaches B) (nef : A.AntiNef) :
    B.AntiNef ∧ (B = A ∨ A.square < B.square) := by
  induction run with
  | refl => exact ⟨nef, .inl rfl⟩
  | tail _ e ih =>
    refine ⟨e.some.antiNef ih.1, .inr (lt_of_le_of_lt ?_ e.some.increase)⟩
    exact ih.2.elim (fun eq ↦ le_of_eq (congrArg square eq.symm)) LT.lt.le

theorem transport (run : A.Reaches B) (c : A.Correction p) : B.Correction p := by
  induction run with
  | refl => exact c
  | tail _ e ih => exact e.some.preserve ih

/-- The anticanonical divisor on a degree-at-most-nine rank-one del Pezzo surface. -/
@[expose] def Point (A : Model k) : Prop :=
  RankOne A.regular (-A.K) ∧ A.square ≤ 9 ∧ ∀ D : SchemeWeilDivisor A.X,
    (∀ i, 0 ≤ D i) → D ≠ 0 → 0 < A.regular.pairing (-A.K) D

theorem exclude_point (hp : 7 ≤ p) (c : A.Correction p) (pt : A.Point) : False := by
  obtain ⟨M, F, eff, ne, _, fixed, eq⟩ := c
  exact point_excluded hp _ M F pt.1 (by simpa [square] using pt.2.1) pt.2.2 eff ne fixed eq

end Surfaces.Red.Model
