/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PositivePrimes
public import Surfaces.Eff.SurfaceProgram
public import Surfaces.Eff.RulingIndex
public import Surfaces.Eff.NefPrime

/-! # The surface program with an anti-nef corrected canonical divisor

The moving part stays nonzero under point contractions. The inequality on
the corrected canonical divisor suffices to exclude a positive endpoint.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A B : Model k} {p : ℕ}

/-- A nonzero nef moving part of multiplicity at least p - 1, with effective remainder. -/
@[expose] def MovingAntiNef (A : Model k) (p : ℕ) : Prop :=
  ∃ M D : SchemeWeilDivisor A.X, (∀ i, 0 ≤ M i) ∧ M ≠ 0 ∧
    (∀ i, 0 ≤ row A.regular i M) ∧ (p - 1) • M ≤ D ∧
    ∀ i, row A.regular i (A.K + D) ≤ 0

namespace MovingAntiNef

theorem step (s : Model.Step A B) (a : MovingAntiNef A p) : MovingAntiNef B p := by
  obtain ⟨M, D, eff, ne, nef, le, rows⟩ := a
  refine ⟨s.data.push M, s.data.push D, fun t ↦ eff (s.data.strict t),
    s.push_ne eff ne nef, s.push_nef nef, ?_, ?_⟩
  · rw [← map_nsmul]
    exact Finsupp.le_def.mpr fun t ↦ Finsupp.le_def.mp le (s.data.strict t)
  intro t
  have pos := s.push_nef (M := -(A.K + D))
    (fun i ↦ by rw [map_neg]; exact neg_nonneg.mpr (rows i)) t
  rw [neg_add, map_add, map_add] at pos
  have eq : row B.regular t (-B.K) = row B.regular t (s.data.push (-A.K)) := by
    rw [row, pairing_comm, s.anticanonical, pairing_comm]
  rw [← eq, map_neg, map_neg, map_neg] at pos
  rw [map_add]
  omega

theorem transport (run : A.Reaches B) (a : MovingAntiNef A p) : MovingAntiNef B p := by
  induction run with
  | refl => exact a
  | tail _ e ih => exact step e.some ih

theorem excludes (hp : 5 ≤ p) (a : MovingAntiNef A p) (pt : PositivePrimes A.regular) :
    False := by
  obtain ⟨M, D, eff, ne, -, le, rows⟩ := a
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ne
  have high := coefficient_bound A.serre
    (fun j ↦ (scaled_effective eff (p - 1) j).trans (Finsupp.le_def.mp le j))
    (by rw [← map_add]; exact rows i) (pt i)
  have coeff : 1 ≤ M i := by
    have := (eff i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm
    omega
  have low := le_mul_of_one_le_right (Int.natCast_nonneg (p - 1)) coeff
  have bound := Finsupp.le_def.mp le i
  rw [Finsupp.smul_apply, nsmul_eq_mul] at bound
  omega

end MovingAntiNef

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] {h : RegularSurface k X}
  {K D : SchemeWeilDivisor X}

theorem nonpos_pair (rows : ∀ i, row h i D ≤ 0) {H : SchemeWeilDivisor X}
    (eff : ∀ i, 0 ≤ H i) : h.pairing D H ≤ 0 := by
  have u := pair_nonneg h (B := -D) eff (fun i ↦ by rw [map_neg]; exact neg_nonneg.mpr (rows i))
  rwa [pairing_comm, map_neg, LinearMap.neg_apply, neg_nonneg] at u

theorem test_of_antiNef (eff : ∀ i, 0 ≤ D i) (ne : D ≠ 0)
    (rows : ∀ i, row h i (K + D) ≤ 0) : ∃ H, NegativeTest h K H := by
  obtain ⟨H, pos, -, ample⟩ := h.positive_section
  have z := nonpos_pair rows pos
  rw [map_add, LinearMap.add_apply] at z
  exact ⟨H, pos, ample, by have := pair_pos h eff ne ample; omega⟩

theorem NegativeRuling.degree_bound (r : NegativeRuling k X K) (th : h.SerreTheory K)
    (rows : ∀ i, row h i (K + D) ≤ 0) : fiberDegree r.g D ≤ 2 := by
  obtain ⟨F, M, -, f⟩ := r.full h
  have z := nonpos_pair rows f.effective
  rw [f.projection, map_add, r.degree th] at z
  by_contra! lt
  exact z.not_gt (mul_pos (by omega) f.positive)

end Surfaces.Eff
