/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MovingSection
public import Surfaces.Red.Frobenius.Cartier

/-! # Cartier multiples of the image of a fiber

Push the whole fiber forward, clear its Cartier index, and pull back.
Negativity bounds the exceptional difference on both sides. No
irreducibility or reducedness of a special fiber is required.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification

variable {k : Type u} [Field k] {S B Y : Scheme.{u}} [S.Over (Spec (.of k))]
  {h : RegularSurface k S} {K C E Δ F W A : SchemeWeilDivisor S} {d : ℤ}
  {p : ℕ} {μ : S ⟶ Y} {L : LineBundleClass S} {i : CodimensionOnePoint S}

/-- Cartier index dividing the given integer, on a normal surface. -/
@[expose] def CartierIndex (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y] (p : ℕ) : Prop :=
  ∀ D : SchemeWeilDivisor Y, ∃ Q : Scheme.CartierDivisor Y, Q.toWeilDivisor = p • D

theorem HeightCover.cartier (h : RegularSurface k S) (b : HeightCover k S p) (hp : 0 < p) :
    CartierIndex b.Y p := by
  have := h.integral
  exact fun D ↦ (Frobenius.p_cartier h b.f hp b.height D).exists

/-- A divisor numerically orthogonal to every contracted curve. -/
@[expose] def FlatExceptional (h : RegularSurface k S) (μ : S ⟶ Y)
    (A : SchemeWeilDivisor S) : Prop :=
  ∀ i : CodimensionOnePoint S, IsClosed {μ (i : S)} → row h i A = 0

theorem FlatExceptional.zero (flat : FlatExceptional h μ A) (supp : Exceptional.Supported μ E) :
    h.pairing E A = 0 := by
  rw [expand_left]
  exact Finset.sum_eq_zero fun i hi ↦ by rw [flat i (supp i hi), mul_zero]

section

variable [IsModification μ] [IsIntegral Y] [IsNoetherian Y] [IsNormalScheme Y]
  [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))] [IsIntegral S]

theorem cleared_transform (h : RegularSurface k S) (μ : S ⟶ Y) [IsModification μ]
    (index : CartierIndex Y p) (F : SchemeWeilDivisor S) :
    ∃ W, Exceptional.Supported μ W ∧ FlatExceptional h μ (p • F + W) := by
  have := h.proper
  have := h.regularScheme
  have := isNoetherian_of_finiteType (S ↘ Spec (.of k))
  let D : SchemeWeilDivisor Y :=
    Finsupp.lcomapDomain (R := ℤ) (strictPrime μ) (strictPrime μ).injective F
  obtain ⟨Q, eq⟩ := index D
  obtain ⟨U, miss, rep⟩ := exceptional_part μ h Q
  refine ⟨strict μ Q.toWeilDivisor + U - p • F, ?_, ?_⟩
  · intro i hi
    apply closed_of_not_strict μ (Y ↘ Spec (.of k)) h.dimension
    rintro ⟨j, rfl⟩
    apply Finsupp.mem_support_iff.mp hi
    rw [Finsupp.sub_apply, Finsupp.add_apply, strict_coeff, miss, add_zero, eq,
      Finsupp.smul_apply, Finsupp.smul_apply]
    exact sub_self _
  · rw [add_sub_cancel]
    exact fun i hi ↦ (Exceptional.contracted (σ := μ) ⟨i, hi⟩).zero rep

end

theorem cleared_row (flat : FlatExceptional h μ (p • F + W)) (cl : IsClosed {μ (i : S)}) :
    row h i W = -(p : ℤ) * row h i F := by
  have e := flat i cl
  rw [map_add, map_nsmul, nsmul_eq_mul] at e
  rw [neg_mul]
  omega

variable [IsModification μ] [IsNoetherian Y] (amp : ∃ a : LineBundleClass Y, a.IsAmple)

include amp in
theorem cleared_effective (nef : ∀ i, 0 ≤ row h i F) (exc : Exceptional.Supported μ W)
    (flat : FlatExceptional h μ (p • F + W)) : ∀ j, 0 ≤ W j := by
  apply exceptional_effective h amp exc
  intro i hi
  rw [cleared_row flat (exc i hi)]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.natCast_nonneg _)) (nef i)

include amp in
theorem cleared_dominates (c : CanonicalCycle h μ p K C E L)
    (bound : (p - 1) • F ≤ (p - 1) • C + E)
    (exc : Exceptional.Supported μ W) (flat : FlatExceptional h μ (p • F + W)) :
    (p - 1) • (p • F + W) ≤ p • ((p - 1) • C + E) := by
  apply sub_nonneg.mp
  apply Finsupp.le_def.mpr
  apply effective_of_exceptional_rows h (μ := μ) amp
  · intro i hi
    have z : W i = 0 := Finsupp.notMem_support_iff.mp fun mem ↦ hi (exc i mem)
    have a := Finsupp.le_def.mp (nsmul_le_nsmul_right bound p) i
    rw [smul_comm] at a
    rw [Finsupp.sub_apply, sub_nonneg]
    simpa only [Finsupp.smul_apply, Finsupp.add_apply, z, add_zero] using a
  intro i hi
  rw [map_sub, map_nsmul, map_nsmul, flat i hi, smul_zero, sub_zero, nsmul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by
    have := c.row_eq i
    have := c.min i hi
    omega)

end Surfaces.Eff
