/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Discrepancy

/-! # Positive boundary on a regular resolution

The comparison first supplies a signed error supported on the exceptional
locus. A strict transform is effective and has no exceptional components.
Applying the sign lemma to the error gives the full effective correction on
the resolution, without clearing any denominators.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  {C D E K : SchemeWeilDivisor X} (h : RegularSurface k X)

noncomputable abbrev primeDiv {X : Scheme.{u}} (i : CodimensionOnePoint X) :
    SchemeWeilDivisor X := Finsupp.single i 1

theorem row_prime (i j : CodimensionOnePoint X) : row h i (primeDiv j) = h.entry i j := by
  rw [row, h.pairing_single, one_mul, one_mul]

theorem line_nsmul (D : SchemeWeilDivisor X) (m : ℕ) :
    h.line (m • D) = h.line D ^ m := by
  induction m with
  | zero => rw [zero_smul, h.line_zero, pow_zero]
  | succ m ih => rw [succ_nsmul, h.line_add, ih, pow_succ]

/-- The effective part on the source of a resolution consists of strict transforms. -/
structure StrictPart (μ : X ⟶ Y) (C : SchemeWeilDivisor X) : Prop where
  effective : ∀ i, 0 ≤ C i
  away : ∀ i : CodimensionOnePoint X, IsClosed {μ (i : X)} → C i = 0

theorem split_prime {i : CodimensionOnePoint X} {m : ℕ} (hm : C i = m)
    (pos : ∀ j, 0 ≤ C j) :
    ∃ R : SchemeWeilDivisor X, C = m • primeDiv i + R ∧ R i = 0 ∧ ∀ j, 0 ≤ R j := by
  classical
  refine ⟨C - m • primeDiv i, (add_sub_cancel ..).symm, ?_, ?_⟩
  · simp [primeDiv, hm]
  intro j
  by_cases eq : j = i
  · subst j
    simp [primeDiv, hm]
  simpa [primeDiv, Finsupp.single_eq_of_ne eq] using pos j

theorem StrictPart.residual {μ : X ⟶ Y} (s : StrictPart μ C)
    {i : CodimensionOnePoint X} {m : ℕ} {R : SchemeWeilDivisor X}
    (eq : C = m • primeDiv i + R) (r : ∀ j, 0 ≤ R j) : StrictPart μ R := by
  refine ⟨r, fun j hj ↦ ?_⟩
  have nonneg : 0 ≤ primeDiv i := Finsupp.single_nonneg.mpr zero_le_one
  have le : 0 ≤ (m • primeDiv i) j := by
    rw [Finsupp.smul_apply, nsmul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (Finsupp.le_def.mp nonneg j)
  have a := s.away j hj
  rw [eq, Finsupp.add_apply] at a
  exact le_antisymm (by omega) (r j)

theorem scaled_effective (pos : ∀ i, 0 ≤ C i) (m : ℕ) (i) : 0 ≤ (m • C) i := by
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (pos i)

theorem scaled_nonzero (pos : ∀ i, 0 ≤ C i) (ne : C ≠ 0)
    (eff : ∀ i, 0 ≤ E i) {m : ℕ} (hm : 0 < m) : m • C + E ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ne
  have strict := (pos i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm
  intro eq
  have hz := DFunLike.congr_fun eq i
  rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, Finsupp.zero_apply] at hz
  exact (add_pos_of_pos_of_nonneg (mul_pos (Int.natCast_pos.mpr hm) strict) (eff i)).ne' hz

variable {μ : X ⟶ Y} [IsModification μ] [IsNoetherian Y]

/-- Nonnegativity on contracted primes suffices, with no assumption about other primes. -/
theorem boundary_effective (amp : ∃ a : LineBundleClass Y, a.IsAmple)
    (min : ∀ j : CodimensionOnePoint X, IsClosed {μ (j : X)} → 0 ≤ row h j K)
    {n : ℕ} (strict : StrictPart μ C) (supp : Exceptional.Supported μ E)
    (num : NumTrivial k X (h.line (K + (n • C + E)))) : ∀ j, 0 ≤ E j := by
  apply exceptional_effective h amp supp
  intro j hj
  have hz := (numTrivial_rows h).mp num j
  have hk := min j (supp j hj)
  have hc := away_nonneg h (scaled_effective strict.effective n) (i := j)
    (by rw [Finsupp.smul_apply, strict.away j (supp j hj), smul_zero])
  rw [map_add, map_add] at hz
  omega

/-- Total transform of a horizontal curve on X downstairs, after extracting
the unique prime dominating it. The last clause records the support over
the prime, including contracted components that meet the strict transform. -/
structure TotalTransform (h : RegularSurface k X) (μ : X ⟶ Y)
    (i : CodimensionOnePoint X) where
  α : ℤ
  positive : 0 < α
  V : SchemeWeilDivisor X
  effective : ∀ j, 0 ≤ V j
  away : V i = 0
  exceptional : Exceptional.Supported μ V
  flat : ∀ j : CodimensionOnePoint X, IsClosed {μ (j : X)} →
    row h j (α • primeDiv i + V) = 0
  nonnegative : 0 ≤ row h i (α • primeDiv i + V)
  cover : ∀ j : CodimensionOnePoint X, IsClosed {μ (j : X)} → 0 < h.entry i j → 0 < V j

end Surfaces.Eff
