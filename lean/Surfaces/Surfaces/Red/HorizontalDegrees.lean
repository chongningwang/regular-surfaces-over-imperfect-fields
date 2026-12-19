/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.NumericalResolution

/-! # Horizontal degrees before identifying the section in red, Lemmas 4.3–4.5 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface

universe u v

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  {ι : Type v} [Fintype ι] [DecidableEq ι] {h : RegularSurface k Y} {p : ℕ}

/-- Degrees over the residue field of the general fiber. The chosen horizontal
prime has positive degree. Other centers can contribute to the nonnegative
remainder. No parity, section or constant field assumption is made here. -/
structure FiberDegrees (R : ExceptionalData h p ι) where
  base : 0 < R.b
  degree : ι → ℕ
  dominates : 0 < degree R.o
  intersection : ∀ i, row h (R.e i) R.F = ↑(R.b * degree i)
  residualDegree : ℕ
  residual : h.pairing R.F R.V = ↑(R.b * residualDegree)
  outside : ℕ
  fiber : (p - 1) * residualDegree + ((∑ i, R.m i * degree i) + outside) = 2

namespace FiberDegrees

variable {R : ExceptionalData h p ι} (D : FiberDegrees R)

include D

/-- The bound from adjunction on the horizontal prime before identifying its
constants. Divisibility of the positive fiber intersection absorbs the weight. -/
theorem sectionBound (hp : 5 ≤ p) :
    p - 1 ≤ 2 + (R.m R.o - 1) * R.n R.o := by
  have hf : 0 < row h (R.e R.o) R.F := by
    rw [D.intersection]
    exact_mod_cast Nat.mul_pos D.base D.dominates
  have w := Int.le_of_dvd hf (row_dvd h (R.e R.o) R.F)
  have eq := R.formula
  rw [map_add, map_add, map_nsmul, map_add, R.residual, R.expand] at eq
  have adj := R.serre.adjunction (R.e R.o)
  rw [R.square] at adj
  have pos := R.positive
  have bound := mul_nonneg
    (show (0 : ℤ) ≤ ↑(p - 1) - 2 by omega)
    (show (0 : ℤ) ≤ row h (R.e R.o) R.F - 1 by omega)
  zify [show 1 ≤ R.m R.o by omega]
  simp only [nsmul_eq_mul] at eq
  linarith [mul_nonneg (Int.natCast_nonneg (p - 1)) (Int.natCast_nonneg (R.v R.o)),
    Int.natCast_nonneg (curveGenus k (R.e R.o)),
    Int.natCast_nonneg (∑ i, R.m i * R.edge i R.o)]

/-- Contributions to the general fiber after applying adjunction. -/
structure Horizontal : Prop where
  residual_zero : D.residualDegree = 0
  multiplicity : R.m R.o = 2
  degree_one : D.degree R.o = 1
  outside_zero : D.outside = 0
  other : ∀ i, i ≠ R.o → R.m i * D.degree i = 0

/-- Solve the fiber equation before imposing any geometric section criterion. -/
theorem horizontal (hp : 5 ≤ p) : D.Horizontal := by
  obtain ⟨zero, eq⟩ := vertical hp D.fiber
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ R.m i * D.degree i)
    (Finset.mem_univ R.o), add_assoc] at eq
  obtain ⟨two, one, rest⟩ := Surfaces.Red.horizontal (weight := 1) hp R.positive D.dominates
    one_pos eq (by simpa using D.sectionBound hp)
  refine ⟨zero, two, one, by omega, fun i ne ↦ ?_⟩
  have le := Finset.single_le_sum (f := fun j ↦ R.m j * D.degree j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ i⟩)
  omega

/-- Positivity of the cleared fiber coefficients propagates from the chosen
prime through the graph over P, even before proving numerical verticality. -/
theorem positiveMultiplicity (hp : 5 ≤ p) (i : ι) : 0 < R.m i := by
  have cut (j : ι) :
      R.c j * R.n j = p * (R.b * D.degree j) + ∑ t, R.c t * R.edge t j := by
    have eq := R.orthogonalF j
    rw [map_add, map_nsmul, D.intersection, R.expand, nsmul_eq_mul] at eq
    zify
    push_cast at eq ⊢
    omega
  have hc : 0 < R.c i := by
    apply pullback_positive R.c R.n R.edge R.o _ _ _ i
    · intro j
      induction R.connected j with
      | refl => exact .refl
      | tail _ step ih => exact .tail ih ((R.incidence _ _ step.1).mpr step.2)
    · rw [cut]
      exact Nat.add_pos_left (Nat.mul_pos (by omega) (Nat.mul_pos D.base D.dominates)) _
    · intro j t
      rw [cut]
      exact le_trans (Finset.single_le_sum (f := fun l ↦ R.c l * R.edge l t)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) (Nat.le_add_left _ _)
  apply Nat.pos_of_mul_pos_right (b := p)
  rw [R.coefficients]
  exact Nat.add_pos_right _ (Nat.mul_pos (by omega) (Nat.add_pos_left hc _))

theorem vertical (hp : 5 ≤ p) (i : ι) (ne : i ≠ R.o) : D.degree i = 0 :=
  (Nat.mul_eq_zero.mp ((D.horizontal hp).other i ne)).resolve_left (D.positiveMultiplicity hp i).ne'

theorem sectionF (hp : 5 ≤ p) (i : ι) :
    row h (R.e i) R.F = if i = R.o then (R.b : ℤ) else 0 := by
  rw [D.intersection]
  split
  · subst i
    rw [(D.horizontal hp).degree_one, mul_one]
  · rename_i ne
    rw [D.vertical hp i ne, mul_zero, Nat.cast_zero]

theorem residual_zero (hp : 5 ≤ p) : h.pairing R.F R.V = 0 := by
  rw [D.residual, (D.horizontal hp).residual_zero, mul_zero, Nat.cast_zero]

/-- Parity and the constant field enter only after the horizontal computation. -/
@[expose] def numerical (hp : 5 ≤ p) (odd : R.b % 2 = 1) (constants : weight k (R.e R.o) = 1) :
    NumericalResolution h p ι where
  toExceptionalData := R
  odd := odd
  moving := D.residualDegree
  rest := D.outside
  generic := by
    obtain ⟨zero, two, _, out, _⟩ := D.horizontal hp
    rw [zero, two, out, mul_zero, zero_add, add_zero]
  sectionF := D.sectionF hp
  constants := constants

end FiberDegrees
end Surfaces.Red
