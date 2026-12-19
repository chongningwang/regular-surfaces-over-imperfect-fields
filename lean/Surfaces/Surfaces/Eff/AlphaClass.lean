/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RationalParts

/-! # A generic additive torsor from a class killed by Frobenius

We keep its rational equation and regular local forms. These suffice for the
normalization and the codimension-one dualizing calculation.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {p m : ℕ} {H : SchemeWeilDivisor X}

/-- The generic equation is irreducible. In a local equation u of H,
the translate (t - b)/u has regular p-th power. -/
structure AlphaClass (p : ℕ) (H : SchemeWeilDivisor X) (a : X.functionField) : Prop where
  nonpower : ∀ b : X.functionField, a ≠ b ^ p
  bound : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ b : X.functionField,
    HasOrder U (p • H) (a - b ^ p)

theorem HasOrder.pow_iff {U : X.Opens} {a : X.functionField} (hp : 0 < p) :
    HasOrder U (p • H) (a ^ p) ↔ HasOrder U H a := by
  have pos : (0 : ℤ) < p := by exact_mod_cast hp
  constructor
  · intro v nz i mem
    have le := v (pow_ne_zero p nz) i mem
    rw [Finsupp.smul_apply, nsmul_eq_mul, Scheme.ord_pow] at le
    exact le_of_mul_le_mul_left le pos
  · intro v nz i mem
    have ne : a ≠ 0 := fun eq ↦ nz (by rw [eq, zero_pow hp.ne'])
    rw [Finsupp.smul_apply, nsmul_eq_mul, Scheme.ord_pow]
    exact mul_le_mul_of_nonneg_left (v ne i mem) pos.le

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Fact p.Prime] [CharP k p]

theorem alpha_of_kernel (h : RegularSurface k X) (nz : h.middle (-H) ≠ 0)
    (van : h.middle (-(p • H)) = 0) : ∃ a, AlphaClass p H a := by
  have := charP_of_injective_ringHom (algebraMap k X.functionField).injective p
  have hp := (Fact.out : p.Prime).pos
  have no : ¬ PartsVanish H := mt (middle_parts h H).mpr nz
  unfold PartsVanish at no
  push Not at no
  obtain ⟨U, mem, w, compat, fail⟩ := no
  obtain ⟨a, good⟩ := (middle_parts h _).mp van U mem (fun x ↦ (w x) ^ p) (by
    intro x y
    rw [← sub_pow_char]
    exact (HasOrder.pow_iff hp).mpr (compat x y))
  refine ⟨a, ?_, fun x ↦ ⟨U x, mem x, w x, good x⟩⟩
  rintro b rfl
  obtain ⟨x, bad⟩ := fail b
  have l := good x
  rw [← sub_pow_char] at l
  exact bad ((HasOrder.pow_iff hp).mp l)

theorem LastTwist.alpha {h : RegularSurface k X} (last : LastTwist h H m) :
    ∃ a, AlphaClass p (m • H) a := by
  apply alpha_of_kernel h
  · rw [← smul_neg]
    exact last.nonzero.ne'
  rw [← smul_neg, ← smul_neg]
  exact last.frobenius (Fact.out : p.Prime).one_lt

end Surfaces.Eff
