/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MinimalRuling
public import Surfaces.Eff.RulingIndex

/-! # The numerical rank of a relatively minimal ruling

Twist a divisor of fiber degree zero by large multiples of a closed
fiber. Riemann–Roch gives a vertical effective representative, hence
a nef one. Orthogonality to the fibers then gives descent.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K D F : SchemeWeilDivisor X}
  {r : NegativeRuling k X K}

namespace NegativeRuling

theorem effective_vertical (r : NegativeRuling k X K) (th : h.SerreTheory K)
    (deg : fiberDegree r.g D = 0) :
    ∃ E M, (∀ j, 0 ≤ E j) ∧ fiberDegree r.g E = 0 ∧
      h.line E = h.line D * pullback r.g M := by
  obtain ⟨F, M, rep, f⟩ := r.full h
  let n := (chi k (h.line D)).natAbs + 1
  have high : 0 < chi k (h.line (D + n • F)) := by
    have a := h.riemannRoch th.bounds th.dual (D + n • F)
    have b := h.riemannRoch th.bounds th.dual D
    have z : h.pairing F F = 0 := by rw [f.projection, f.vertical, zero_mul]
    simp only [map_sub, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply,
      nsmul_eq_mul, h.pairing_comm F D, h.pairing_comm F K, z, f.projection, deg,
      zero_mul, mul_zero, r.degree th] at a
    rw [map_sub] at b
    have le := le_mul_of_one_le_right (Int.natCast_nonneg n)
      (show 1 ≤ eulerDegree k M from f.positive)
    have lt : -chi k (h.line D) < n := by unfold n; omega
    linarith
  have twist : fiberDegree r.g (D + n • F) = 0 := by
    rw [map_add, deg, map_nsmul, f.vertical, smul_zero, zero_add]
  obtain ⟨E, eff, eq | eq⟩ := h.effective_or_dual th.dual _ high
  · exact ⟨E, M ^ n, eff, (equal_fiberDegree h r.base rep f.positive eq).trans twist,
      by rw [eq, h.line_add, line_nsmul, rep, pullback_pow]⟩
  have t := equal_fiberDegree h r.base rep f.positive eq
  rw [map_sub, twist, sub_zero] at t
  exact (r.negative.not_ge (t ▸ fiberDegree_nonneg r.g eff)).elim

end NegativeRuling

namespace RelMinimal

variable (a : RelMinimal h r) (th : h.SerreTheory K)

include a

theorem one_component {i : CodimensionOnePoint X} (cl : IsClosed {r.g (i : X)})
    {M : LineBundleClass r.B} (rep : h.line F = pullback r.g M)
    (eff : ∀ j, 0 ≤ F j) (supp : ∀ j : CodimensionOnePoint X, j ∈ F.support ↔ r.g j = r.g i)
    (deg : fiberDegree r.g D = 0) : row h i D = 0 := by
  have e : F = Finsupp.single i (F i) := by
    apply Finsupp.ext
    intro j
    by_cases eq : j = i
    · simp [eq]
    exact (Finsupp.notMem_support_iff.mp (fun hj ↦ eq ((a.prime cl).2.2 j
      ((supp j).mp hj)))).trans (Finsupp.single_eq_of_ne eq).symm
  have z : h.pairing F D = 0 := by rw [h.pairing_comm, fiber_pairing h r.base rep, deg, zero_mul]
  have pos := (eff i).lt_of_ne (Finsupp.mem_support_iff.mp ((supp i).mpr rfl)).symm
  nth_rw 1 [e] at z
  rw [← mul_one (F i), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left pos.ne'

theorem orthogonal (deg : fiberDegree r.g D = 0) (i : CodimensionOnePoint X)
    (cl : IsClosed {r.g (i : X)}) : row h i D = 0 := by
  obtain ⟨F, M, rep, -, eff, supp, -⟩ := closed_fiber h cl (r.connected _ cl)
  exact a.one_component cl rep eff supp deg

include th

theorem descent (deg : fiberDegree r.g D = 0) : ∃ M, h.line D = pullback r.g M := by
  obtain ⟨E, M, eff, vert, eq⟩ := r.effective_vertical th deg
  obtain ⟨N, e⟩ := vertical_descent h r.base th (r.degree th) r.connected
    (fun _ hj ↦ closed_of_fiberDegree_zero h r.base r.ample eff vert hj) (a.orthogonal vert)
  exact ⟨N / M, by rw [div_eq_mul_inv, pullback_mul, pullback_inv, ← e, eq, mul_inv_cancel_right]⟩

theorem square (deg : fiberDegree r.g D = 0) : h.pairing D D = 0 := by
  obtain ⟨M, rep⟩ := a.descent th deg
  rw [fiber_pairing h r.base rep, deg, zero_mul]

theorem isotropic (sq : h.pairing K K = 0) (orth : h.pairing D K = 0) :
    h.pairing D D = 0 := by
  let d := fiberDegree r.g D
  have deg : fiberDegree r.g ((2 : ℤ) • D + d • K) = 0 := by
    rw [map_add, map_zsmul, map_zsmul, r.degree th, smul_eq_mul, smul_eq_mul]
    unfold d
    ring
  have z := a.square th deg
  simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
    h.pairing_comm K D, orth, sq, mul_zero] at z
  omega

end RelMinimal

end Surfaces.Eff
