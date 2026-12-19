/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.IndexBound

/-! # Transport of the integral index estimate

Track the square of the test divisor separately from the canonical
square. Equality under a point contraction is equivalent to degree
zero on its exceptional curve.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A B : Model k} {n e : ℕ}
  {D H E : SchemeWeilDivisor A.X}

theorem push_square (s : Model.Step A B) (H : SchemeWeilDivisor A.X) :
    A.regular.pairing H H ≤ B.regular.pairing (s.data.push H) (s.data.push H) ∧
    (row A.regular s.data.e H ≠ 0 →
      A.regular.pairing H H < B.regular.pairing (s.data.push H) (s.data.push H)) := by
  obtain ⟨L, rep, eq⟩ := s.data.lift (s.data.push H)
  have proj := s.data.projection _ rep H
  have sq := s.data.projection _ rep L
  rw [eq] at sq
  let a := (H - L) s.data.e
  have dec : H - L = Finsupp.single s.data.e a := by
    apply Finsupp.ext
    intro i
    rcases s.data.cover i with rfl | ⟨t, rfl⟩
    · rw [Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne (s.data.separate t), Finsupp.sub_apply, sub_eq_zero]
    exact DFunLike.congr_fun eq.symm t
  have diff : A.regular.pairing H H - B.regular.pairing (s.data.push H) (s.data.push H) =
      a * a * (-weight k s.data.e) := by
    have z := congrArg (fun T ↦ A.regular.pairing T T) dec
    simp only [map_sub, LinearMap.sub_apply, A.regular.pairing_comm L H, proj, sq,
      pairing_single, exceptional_self A.regular _ s.data.first] at z
    omega
  have w := neg_neg_of_pos (A.regular.weight_positive s.data.e)
  constructor
  · exact sub_nonpos.mp (diff.trans_le (mul_nonpos_of_nonneg_of_nonpos
      (mul_self_nonneg _) w.le))
  intro ne
  have nz : a ≠ 0 := by
    intro ha
    rw [ha, Finsupp.single_zero, sub_eq_zero] at dec
    exact ne (dec.symm ▸ s.data.contracted.zero rep)
  exact sub_neg.mp (diff.trans_lt (mul_neg_of_pos_of_neg (mul_self_pos.mpr nz) w))

theorem EffectiveMultiple.push (m : EffectiveMultiple A.regular H D e) (s : Model.Step A B) :
    EffectiveMultiple B.regular (s.data.push H) (s.data.push D) e := by
  refine ⟨m.pos, fun j ↦ m.eff (s.data.strict j), ?_⟩
  apply DFunLike.ext
  intro T
  obtain ⟨U, eq, -⟩ := s.data.lift T
  rw [LinearMap.smul_apply, ← s.data.projection _ eq, ← s.data.projection _ eq, m.multiple,
    LinearMap.smul_apply]

theorem IndexRelation.push (rel : IndexRelation A H E n) (s : Model.Step A B) :
    IndexRelation B (s.data.push H) (s.data.push E) n := by
  refine ⟨s.push_nef rel.nef, rel.big.trans_le (push_square s H).1,
    fun j ↦ rel.eff (s.data.strict j), ?_⟩
  apply DFunLike.ext
  intro T
  obtain ⟨U, eq, -⟩ := s.data.lift T
  rw [s.anticanonical, LinearMap.add_apply, LinearMap.smul_apply, ← s.data.projection _ eq,
    ← s.data.projection _ eq, ← s.data.projection _ eq, rel.canonical, LinearMap.add_apply,
    LinearMap.smul_apply]

theorem IndexRelation.transport (rel : IndexRelation A H E n)
    (m : EffectiveMultiple A.regular H D e) (run : Blowdowns A B) :
    ∃ H' D' E', IndexRelation B H' E' n ∧ EffectiveMultiple B.regular H' D' e ∧
      A.regular.pairing H H ≤ B.regular.pairing H' H' := by
  induction run with
  | refl => exact ⟨_, _, _, rel, m, le_rfl⟩
  | head s _ _ ih =>
    obtain ⟨T, D', E', r, u, le⟩ := ih (rel.push s) (m.push s)
    exact ⟨T, D', E', r, u, (push_square s H).1.trans le⟩

theorem IndexRelation.bound_run (rel : IndexRelation A H E n)
    (m : EffectiveMultiple A.regular H D e) (run : Blowdowns A B) (pt : PositiveEnd B) :
    n ≤ e + 2 := by
  obtain ⟨_, _, _, r, t, -⟩ := rel.transport m run
  exact r.bound pt t

theorem step_negative (s : Model.Step A B) : row A.regular s.data.e A.K < 0 := by
  let _ := curveOver k s.data.e
  have genus : curveGenus k s.data.e = 0 :=
    s.data.first.finrank_cohomology_one_trivial_eq_zero k
  have adj := A.serre.adjunction s.data.e
  rw [genus, Nat.cast_zero, exceptional_self A.regular _ s.data.first] at adj
  have := A.regular.weight_positive s.data.e
  omega

end Surfaces.Eff
