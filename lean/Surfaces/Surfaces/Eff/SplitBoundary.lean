/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MinimalRuling
public import Surfaces.Eff.IndexTransport

/-! # Anticanonical boundaries with nef horizontal part

Track the two parts separately under vertical blowdowns. A relatively
minimal endpoint with canonical square zero has no vertical part,
and cannot be reached by even one nontrivial blowdown.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A B : Model k} {H V : SchemeWeilDivisor A.X}
  {r : NegativeRuling k A.X A.K}

/-- Only the vertical part may initially fail to be nef. -/
structure SplitBoundary (A : Model k) (r : NegativeRuling k A.X A.K)
    (H V : SchemeWeilDivisor A.X) : Prop where
  positive : ∀ i, 0 ≤ H i
  nef : ∀ i, 0 ≤ row A.regular i H
  effective : ∀ i, 0 ≤ V i
  vertical : fiberDegree r.g V = 0
  canonical : A.regular.pairing (-A.K) = A.regular.pairing H + A.regular.pairing V

namespace SplitBoundary

variable (b : SplitBoundary A r H V)

include b

theorem push (s : Model.Step A B) {t : NegativeRuling k B.X B.K}
    (deg : ∀ D, fiberDegree t.g (s.data.push D) = fiberDegree r.g D) :
    SplitBoundary B t (s.data.push H) (s.data.push V) := by
  refine ⟨fun i ↦ b.positive (s.data.strict i), s.push_nef b.nef,
    fun i ↦ b.effective (s.data.strict i), (deg V).trans b.vertical, ?_⟩
  apply DFunLike.ext
  intro T
  obtain ⟨U, eq, -⟩ := s.data.lift T
  rw [s.anticanonical, LinearMap.add_apply, ← s.data.projection _ eq,
    ← s.data.projection _ eq, ← s.data.projection _ eq, b.canonical, LinearMap.add_apply]

theorem anti (a : RelMinimal A.regular r) : A.AntiNef := by
  intro i
  rw [row, A.regular.pairing_comm, b.canonical, LinearMap.add_apply,
    A.regular.pairing_comm, A.regular.pairing_comm V]
  exact add_nonneg (b.nef i) ((a.vertical b.effective b.vertical).1 i)

theorem flat (a : RelMinimal A.regular r) (sq : A.regular.pairing A.K A.K = 0) :
    V = 0 ∧ A.regular.pairing H H = 0 := by
  have le := pair_nonneg A.regular b.positive (b.anti a)
  rw [map_neg] at le
  have eq := DFunLike.congr_fun b.canonical A.K
  rw [map_neg, LinearMap.neg_apply, sq, neg_zero, LinearMap.add_apply] at eq
  have z : V = 0 := by
    by_contra ne
    have := (a.vertical b.effective b.vertical).2 ne
    omega
  have c := b.canonical
  rw [z, map_zero, add_zero] at c
  refine ⟨z, ?_⟩
  rw [← c, map_neg, LinearMap.neg_apply, A.regular.pairing_comm, ← c,
    map_neg, LinearMap.neg_apply, sq, neg_zero, neg_zero]

theorem obstruction (s : Model.Step A B) (z : s.data.push V = 0)
    (sq : B.regular.pairing (s.data.push H) (s.data.push H) = 0) : False := by
  have orth : row A.regular s.data.e H = 0 := by
    by_contra ne
    exact (pair_nonneg A.regular b.positive b.nef).not_gt ((push_square s H).2 ne |>.trans_eq sq)
  have supp : V = Finsupp.single s.data.e (V s.data.e) := by
    apply DFunLike.ext
    intro i
    rcases s.data.cover i with rfl | ⟨t, rfl⟩
    · simp
    rw [Finsupp.single_eq_of_ne (s.data.separate t)]
    exact DFunLike.congr_fun z t
  have nonpos : row A.regular s.data.e V ≤ 0 := by
    rw [row, supp, pairing_single, one_mul, exceptional_self A.regular _ s.data.first]
    exact mul_nonpos_of_nonneg_of_nonpos (b.effective _) (neg_nonpos.mpr
      (A.regular.weight_positive _).le)
  have neg := step_negative s
  have eq := DFunLike.congr_fun b.canonical (Finsupp.single s.data.e 1)
  rw [A.regular.pairing_comm, map_neg, LinearMap.add_apply, A.regular.pairing_comm H,
    A.regular.pairing_comm V] at eq
  unfold row at orth nonpos neg
  omega

end SplitBoundary

end Surfaces.Eff
