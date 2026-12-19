/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Bidegrees
public import Surfaces.Eff.NormalBundle

/-! # Restriction bounds for the three kinds of horizontal support

For a component of coefficient one the adjoint line itself is the
restriction. In the double case, the equality in the intersection
calculation also excludes every exceptional prime meeting the section.
Only the tangent calculation on this one curve is required.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {S Y : Scheme.{u}} [S.Over (Spec (.of k))]
  {h : RegularSurface k S} {μ : S ⟶ Y} {K C E : SchemeWeilDivisor S}
  {p m : ℕ} {L : LineBundleClass S} {i : CodimensionOnePoint S}

/-- The curve is not contracted, and no contracted curve meets it. -/
@[expose] def Clear (h : RegularSurface k S) (μ : S ⟶ Y) (i : CodimensionOnePoint S) : Prop :=
  ¬ IsClosed {μ (i : S)} ∧ ∀ j : CodimensionOnePoint S,
    IsClosed {μ (j : S)} → h.entry i j = 0

theorem clear_of_zero (A : TotalTransform h μ i) (non : ¬ IsClosed {μ (i : S)})
    (zero : row h i A.V = 0) : Clear h μ i := by
  refine ⟨non, fun j hj ↦ ?_⟩
  have ne : i ≠ j := fun eq ↦ non (eq.symm ▸ hj)
  by_contra nz
  have pos := (h.entry_facts ne).2.lt_of_ne (Ne.symm nz)
  exact nz (entry_zero_of_row h A.effective A.away zero
    (Finsupp.mem_support_iff.mpr (A.cover j hj pos).ne'))

namespace CanonicalCycle

variable (c : CanonicalCycle h μ p K C E L) (mult : C i = m) (pos : 0 < m)
  (gen : weight k i ≤ (curveGenus k i : ℤ))

include c mult pos gen

theorem simple (coeff : ((p - 1 : ℕ) : ℤ) * m = 1) :
    pullback (prime i).subschemeι L = 1 := by
  obtain ⟨R, -, s, eq⟩ := c.extract mult pos gen
  rw [coeff] at s eq
  obtain ⟨genus, rest, exc⟩ := s.simple
  rw [← eq, restrict_balance s (adjoint_trivial c.theory genus) rest exc,
    sub_self, zpow_zero]

theorem double [IsModification μ] [IsNoetherian Y]
    (amp : ∃ a : LineBundleClass Y, a.IsAmple)
    (coeff : ((p - 1 : ℕ) : ℤ) * m = 2) (A : TotalTransform h μ i) :
    (curveGenus k i : ℤ) = weight k i ∧ h.entry i i = 0 ∧ Clear h μ i ∧
    (∀ j, i ≠ j → 0 < h.entry i j → C j = 0) ∧
    pullback (prime i).subschemeι (h.line C) = normalLine h i ^ m ∧
    pullback (prime i).subschemeι L = normalLine h i := by
  obtain ⟨R, decomp, s, eq⟩ := c.extract mult pos gen
  rw [coeff] at s eq
  obtain ⟨genus, rest, exc, square, disj⟩ := s.double amp A
  have pm : (p - 1 : ℕ) ≠ 0 := fun e ↦ by norm_num [e] at coeff
  have non : ¬ IsClosed {μ (i : S)} := fun cl ↦ by have := c.strict.away i cl; omega
  have away : R i = 0 := by
    have a := s.rest
    rw [Finsupp.smul_apply, nsmul_eq_mul] at a
    exact (mul_eq_zero.mp a).resolve_left (Int.natCast_ne_zero.mpr pm)
  have r : row h i R = 0 := by
    rw [map_nsmul, nsmul_eq_mul] at rest
    exact (mul_eq_zero.mp rest).resolve_left (Int.natCast_ne_zero.mpr pm)
  have eff (j) : 0 ≤ R j := by
    have b := s.residual.effective j
    rw [Finsupp.smul_apply, nsmul_eq_mul] at b
    exact nonneg_of_mul_nonneg_right b (Int.natCast_pos.mpr (Nat.pos_of_ne_zero pm))
  refine ⟨genus, square, clear_of_zero A non disj, ?_, ?_, ?_⟩
  · intro j ne meet
    rw [decomp, Finsupp.add_apply, Finsupp.smul_apply, primeDiv,
      Finsupp.single_eq_of_ne ne.symm, smul_zero, zero_add]
    by_contra nz
    exact meet.ne' (entry_zero_of_row h eff away r (Finsupp.mem_support_iff.mpr nz))
  · rw [decomp, h.line_add, line_nsmul, pullback_mul, restrict_trivial h eff away r,
      mul_one, pullback_pow]
  · rw [← eq, restrict_balance s (adjoint_trivial c.theory genus) (by
      rw [map_nsmul, r, smul_zero]) exc]
    norm_num

theorem section_bound [IsModification μ] [IsNoetherian Y]
    (amp : ∃ a : LineBundleClass Y, a.IsAmple)
    (coeff : ((p - 1 : ℕ) : ℤ) * m = 2) (A : TotalTransform h μ i)
    (exterior : ExteriorSequence (prime i).subscheme)
    (tangent : (curveGenus k i : ℤ) = weight k i → Clear h μ i →
      TangentMap (normalLine h i) (pullback (prime i).subschemeι (h.line C))⁻¹) :
    pullback (prime i).subschemeι L ^ m = 1 ∨
      pullback (prime i).subschemeι L ^ (m + 1) = 1 := by
  let _ := curveOver k i
  have := h.prime_curve i
  obtain ⟨genus, square, clear, _, normal, eq⟩ := c.double mult pos gen amp coeff A
  have map := tangent genus clear
  rw [normal] at map
  rw [eq]
  exact normal_bundle exterior ((normal_degree h i).trans square) map

end CanonicalCycle

end Surfaces.Eff
