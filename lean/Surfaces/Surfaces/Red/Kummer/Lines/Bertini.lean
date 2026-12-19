/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Lines.Radial

/-! # Irreducibility along general parallel lines -/

public section
noncomputable section

open Polynomial

namespace Surfaces.Red.Kummer

universe u

/-- A nonzero multiple of the derivative modulo the polynomial is a certificate
of separability on a principal open of the coefficient space. -/
lemma separable_certificate {R : Type u} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    {p : R[X]} (mon : p.Monic) (irr : Irreducible p) (der : derivative p ≠ 0) :
    ∃ r : R, r ≠ 0 ∧ ∀ (k : Type u) [Field k] (f : R →+* k),
      f r ≠ 0 → (p.map f).Separable := by
  have := AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp irr)
  have := mon.finite_adjoinRoot
  have ne := AdjoinRoot.mk_ne_zero_of_natDegree_lt mon der
    (natDegree_derivative_lt (mon.natDegree_pos.mpr irr.ne_one).ne')
  obtain ⟨r, nr, y, eq⟩ := (IsAlgebraic.of_finite (R := R) _).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero ne)
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  have dvd : p ∣ C r - derivative p * g := by
    apply (AdjoinRoot.mk_eq_zero).mp
    rw [map_sub, map_mul, AdjoinRoot.mk_C, sub_eq_zero]
    exact eq
  obtain ⟨h, hh⟩ := dvd
  refine ⟨r, nr, fun k _ f hr ↦ ?_⟩
  have rel : C r = p * h + derivative p * g := sub_eq_iff_eq_add.mp hh
  have mapped := congrArg (Polynomial.map f) rel
  rw [map_C, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    ← derivative_map] at mapped
  refine ⟨C (f r)⁻¹ * h.map f, C (f r)⁻¹ * g.map f, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm (h.map f), mul_comm (g.map f),
    ← mapped, ← map_mul, inv_mul_cancel₀ hr, map_one]

variable {k : Type u} [Field k]

/-- Substitute y = d + T and x = a + m y. -/
@[expose] def lineSub (d m a : k) : Plane k →+* k[X] :=
  planeMap C (C (a + m * d) + C m * X) (C d + X)

lemma lineSub_eq (d m a : k) :
    (mapRingHom (atPoint m (a + m * d))).comp (movingLine d) = lineSub d m a := by
  apply plane_ext <;> simp [movingLine, atPoint, lineSub, mapRingHom]

/-- The exceptional lines lie in the zero set of a nonzero polynomial in the
slope m and the intercept a. -/
theorem general_irreducible [IsAlgClosed k] {p : (Plane k)[X]} (mon : p.Monic)
    (irr : Irreducible p) (der : derivative p ≠ 0) :
    ∃ d : k, ∃ Q : k[X][X], Q ≠ 0 ∧ ∀ m a : k, (Q.eval (C m)).eval a ≠ 0 →
      Irreducible (p.map (lineSub d m a)) := by
  obtain ⟨r, nr, cert⟩ := separable_certificate mon irr der
  obtain ⟨c, d, hcd⟩ := nonzero_at nr
  have row (x : k) : (evalRingHom x).comp (throughPoint d) = atPoint x d := by
    apply plane_ext <;> simp [throughPoint, atPoint]
  have ne : throughPoint d r ≠ 0 := by
    intro h
    apply hcd
    rw [← row, RingHom.comp_apply, h, map_zero]
  have dense := dense_radial mon irr d _ ne fun x hx ↦ cert k _ (by
    rw [← row, RingHom.comp_apply]; exact hx)
  obtain ⟨D, nD, good⟩ := dense.spread (mon.map _) (by
    rw [mon.natDegree_map]; exact (mon.natDegree_pos.mpr irr.ne_one).ne') k
  let q := planeMap (C.comp C) X (C X + X * C (C d)) D
  have ev (m a : k) : (q.eval (C m)).eval a = atPoint m (a + m * d) D := by
    have eq : ((evalRingHom a).comp (evalRingHom (C m))).comp
        (planeMap (C.comp C) X (C X + X * C (C d))) = atPoint m (a + m * d) := by
      apply plane_ext <;> simp [atPoint, -X_mul_C]
    rw [← eq]
    rfl
  have nq : q ≠ 0 := by
    obtain ⟨m, b, hmb⟩ := nonzero_at nD
    intro h
    have e := ev m (b - m * d)
    rw [sub_add_cancel, h, eval_zero, eval_zero] at e
    exact hmb e.symm
  refine ⟨d, q, nq, fun m a ha ↦ ?_⟩
  rw [← lineSub_eq, ← map_map]
  exact good _ ((ev m a) ▸ ha)

/-- Given a monic irreducible polynomial over the plane with nonzero derivative,
choose one direction in which only finitely many parallel lines can split it. -/
theorem parallel_irreducible [IsAlgClosed k] {p : (Plane k)[X]} (mon : p.Monic)
    (irr : Irreducible p) (der : derivative p ≠ 0) :
    ∃ d m : k, ∃ s : Set k, s.Finite ∧ ∀ a ∉ s, Irreducible (p.map (lineSub d m a)) := by
  obtain ⟨d, Q, nQ, good⟩ := general_irreducible mon irr der
  obtain ⟨m, hm⟩ := choose_slope nQ
  exact ⟨d, m, _, finite_setOfPred_isRoot hm, fun a ha ↦ good m a ha⟩

end Surfaces.Red.Kummer
