/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.IndexTransport

/-! # The ruling bound for an anticanonical index

The intersection form is negative semidefinite on the space of
divisors of fiber degree zero. In particular a nef divisor of
positive square has positive integral fiber degree.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {H K T F : SchemeWeilDivisor X} {d : ℤ}
  {B : Scheme.{u}} [IsIntegral B] {g : X ⟶ B}

theorem NegativeRuling.full (r : NegativeRuling k X K) (s : RegularSurface k X) :
    ∃ F M, s.line F = pullback r.g M ∧ FullFiber s r.g F (eulerDegree k M) := by
  have := Scheme.IsCurveOver.isNoetherian k r.B
  obtain ⟨b, _, cl⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := r.B))
  obtain ⟨F, M, rep, deg, eff, supp, -⟩ := closed_fiber s cl (r.connected b cl)
  have pos : 0 < eulerDegree k M := deg.symm ▸ Int.natCast_pos.mpr
    (Nat.pos_of_ne_zero ((r.B ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed cl))
  have vert : fiberDegree r.g F = 0 := fiberDegree_vertical r.g fun i hi ↦
    vertical_prime (k := k) (((supp i).mp hi).symm ▸ cl)
  exact ⟨F, M, rep, pos, eff, vert, fiber_pairing s r.base rep⟩

theorem FullFiber.nonpositive (f : FullFiber h g F d) (t : NegativeTest h K T)
    (th : h.SerreTheory K) (neg : fiberDegree g K < 0) (zero : fiberDegree g H = 0) :
    h.pairing H H ≤ 0 := by
  have ne : F ≠ 0 := by
    intro eq
    have a := f.projection K
    rw [eq, map_zero] at a
    exact (mul_neg_of_neg_of_pos neg f.positive).ne a.symm
  have pos := pair_pos h f.effective ne t.positive
  let U := h.pairing F T • H - h.pairing H T • F
  have orth : h.pairing U T = 0 := by
    simp only [U, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have b := t.hodge th orth
  have z : h.pairing F H = 0 := by rw [h.pairing_comm, f.projection, zero, zero_mul]
  have c : h.pairing H F = 0 := by rw [h.pairing_comm, z]
  have v : h.pairing F F = 0 := by rw [f.projection, f.vertical, zero_mul]
  simp only [U, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
    z, c, v, mul_zero, sub_zero] at b
  exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right b pos) pos

variable {A : Model k} {n : ℕ} {D E J : SchemeWeilDivisor A.X}
    (rel : IndexRelation A D E n) (t : NegativeTest A.regular A.K J)
    (r : NegativeRuling k A.X A.K)

include rel r

theorem IndexRelation.fiber_equation : n * fiberDegree r.g D + fiberDegree r.g E = 2 := by
  obtain ⟨F, M, -, f⟩ := r.full A.regular
  have q := DFunLike.congr_fun rel.canonical F
  rw [map_neg, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul,
    f.projection, f.projection, f.projection, r.degree A.serre] at q
  apply mul_right_cancel₀ f.positive.ne'
  rw [add_mul, mul_assoc, ← q]
  ring

include t

theorem IndexRelation.horizontal : 0 < fiberDegree r.g D := by
  obtain ⟨F, M, -, f⟩ := r.full A.regular
  have ne : fiberDegree r.g D ≠ 0 :=
    fun z ↦ rel.big.not_ge (f.nonpositive t A.serre r.negative z)
  have nn := pair_nonneg A.regular f.effective rel.nef
  rw [A.regular.pairing_comm, f.projection] at nn
  exact (nonneg_of_mul_nonneg_left nn f.positive).lt_of_ne ne.symm

theorem IndexRelation.ruling_bound : n ≤ 2 := by
  have pos := rel.horizontal t r
  have le := le_mul_of_one_le_right (Int.natCast_nonneg n) (show 1 ≤ fiberDegree r.g D from pos)
  have := rel.fiber_equation r
  have := fiberDegree_nonneg r.g rel.eff
  omega

theorem IndexRelation.degree_one (hn : 2 ≤ n) :
    n = 2 ∧ fiberDegree r.g D = 1 ∧ fiberDegree r.g E = 0 := by
  have n2 : n = 2 := le_antisymm (rel.ruling_bound t r) hn
  have eq := rel.fiber_equation r
  rw [n2, Nat.cast_ofNat] at eq
  have := rel.horizontal t r
  have := fiberDegree_nonneg r.g rel.eff
  omega

end Surfaces.Eff
