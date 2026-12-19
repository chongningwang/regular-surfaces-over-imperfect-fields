/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NefTest
public import Surfaces.Eff.FlatTwist
public import Surfaces.Eff.FlatSystems

/-! # The dimension of the anticanonical system twisted by a fiber

Decreasing middle cohomology after duality gives vanishing. The
dimension is three times the residue degree.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A : Model k} {r : NegativeRuling k A.X A.K}
  {D F : SchemeWeilDivisor A.X} {j : CodimensionOnePoint r.B}

namespace FlatRuling

variable (a : FlatRuling A r) (eff : ∀ i, 0 ≤ D i)
  (num : NumTrivial k A.X (A.regular.line (A.K + D)))
  (c : CurvePull A.regular r.g (primeDiv j) F)

include a num

theorem boundary_nef (i) : 0 ≤ row A.regular i D := by
  have p : 0 ≤ row A.regular i (-A.K) := a.nef i
  have z := (numTrivial_rows A.regular).mp num i
  rw [map_neg] at p
  rw [map_add] at z
  omega

theorem boundary_square : A.regular.pairing D D = 0 :=
  a.minimal.isotropic A.serre a.exception.2.1 (a.orthogonal num)

include c

omit a in
theorem boundary_fiber : A.regular.pairing D F = 2 * baseDegree k (primeDiv j) := by
  have z := numTrivial_pair A.regular num F
  rw [map_add, LinearMap.add_apply, c.projection r.base A.K, r.degree A.serre] at z
  omega

theorem twist_euler : chi k (A.regular.line (F + D)) = 3 * baseDegree k (primeDiv j) := by
  have rr := A.regular.riemannRoch A.serre.bounds A.serre.dual (F + D)
  rw [a.exception.2.2, map_sub, map_add A.regular.pairing, LinearMap.add_apply,
    LinearMap.add_apply, map_add, map_add, A.regular.pairing_comm F D,
    A.regular.pairing_comm F A.K, a.boundary_square num, a.orthogonal num,
    boundary_fiber num c, c.projection r.base F, c.projection r.base A.K,
    c.vertical, r.degree A.serre] at rr
  omega

include eff

theorem twist_vanish : A.regular.middle (F + D) = 0 := by
  have nonzero : ¬ NumTrivial k A.X (A.regular.line A.K) := fun n ↦
    r.negative.ne (fiberDegree_zero A.regular r.base r.ample n)
  obtain ⟨T, t⟩ := negative_test_of_nef A.regular a.nef nonzero
  have full := c.full r.base
  have nef (i) : 0 ≤ row A.regular i (F - A.K + D) := by
    rw [sub_eq_add_neg, map_add, map_add]
    exact add_nonneg (add_nonneg (full.nef i) (a.nef i)) (a.boundary_nef num i)
  have pos : 0 < A.regular.pairing (F - A.K) T := by
    rw [map_sub, LinearMap.sub_apply]
    exact sub_pos.mpr (t.negative.trans_le
      (pair_nonneg A.regular full.effective (fun i ↦ (t.positive i).le)))
  have high : 0 < A.regular.pairing (F - A.K) (F - A.K + D) := by
    rw [map_add, map_sub A.regular.pairing, LinearMap.sub_apply, LinearMap.sub_apply,
      map_sub, map_sub, A.regular.pairing_comm F A.K, A.regular.pairing_comm F D,
      A.regular.pairing_comm A.K D, a.orthogonal num, boundary_fiber num c,
      a.exception.2.1, full.projection F, full.projection A.K, full.vertical, r.degree A.serre]
    have := full.positive
    omega
  have step := t.decrease A.serre eff nef pos high
  rw [show -(F - A.K + D) = A.K - (F + D) by abel, neg_sub, ← model_middle_symmetry,
    ← model_middle_symmetry, a.fiber_vanish c] at step
  exact le_antisymm step (A.regular.middle_nonneg _)

theorem twist_dimension :
    (Module.finrank k (systemSpace k (F + D)) : ℤ) = 3 * baseDegree k (primeDiv j) := by
  obtain ⟨L, eq⟩ := mk_surjective (A.regular.line (F + D))
  obtain ⟨e⟩ := surface_system_equiv (F + D) A.regular L eq
  rw [← e.finrank_eq, ← r.h0 (by rw [map_add, c.vertical, zero_add]
                                 exact fiberDegree_nonneg r.g eff) L eq.symm,
    a.twist_vanish eff num c, add_zero, a.twist_euler num c]

end FlatRuling

end Surfaces.Eff
