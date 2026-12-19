/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Flags

/-! # The normal-bundle bound for a section

The flag refines the trivial bundle of derivations into copies of the
structure sheaf. Only one quotient can contribute a normal factor.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

theorem trivial_normal_product {G : Type*} [Monoid G] {N : G} {r : ℕ} {t : List G}
    (h : t.Sublist (List.replicate r 1 ++ [N, 1])) : t.prod = 1 ∨ t.prod = N := by
  induction r generalizing t with
  | zero =>
    change t.Sublist [N, 1] at h
    cases h <;> rename_i h <;> cases h <;> rename_i h <;> cases h <;> simp
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append] at h
    cases h with
    | cons _ sub => exact ih sub
    | cons_cons _ sub => simpa using ih sub

variable {C : Scheme.{u}} {N : LineBundleClass C} {m : ℕ}

/-- The output of restricting the determinant of a saturated distribution
to a smooth genus-one curve, including its inclusion in the tangent wedge.
No splitting on global sections is required. -/
@[expose] def TangentMap (N D : LineBundleClass C) : Prop :=
  ∃ (T : C.Modules) (r q : ℕ) (L : InvertibleSheaf C) (f : L.obj ⟶ wedge q T),
    LineFlag T (List.replicate r 1 ++ [N, 1]) ∧ mk L = D ∧ f ≠ 0

variable {k : Type u} [Field k] [C.Over (Spec (.of k))] [C.IsCurveOver k]

/-- Eff, Lemma caseB-normal-bundle. -/
theorem normal_bundle (ext : ExteriorSequence C)
    (deg : eulerDegree k N = 0) (map : TangentMap N ((N ^ m)⁻¹)) :
    N ^ m = 1 ∨ N ^ (m + 1) = 1 := by
  obtain ⟨T, r, q, L, f, flag, eq, ne⟩ := map
  have dl : eulerDegree k (mk L) = 0 := by rw [eq, degree_inv, degree_pow, deg, mul_zero, neg_zero]
  have zero : ∀ b ∈ List.replicate r 1 ++ [N, 1], eulerDegree k b = 0 := by
    intro b hb
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    rcases hb with ⟨-, rfl⟩ | rfl | rfl <;> first | exact deg | exact eulerDegree_one k
  obtain ⟨t, sub, et⟩ := flag.factor ext zero dl f ne
  rw [eq] at et
  rcases trivial_normal_product sub with h | h
  · exact Or.inl (inv_eq_one.mp (et.trans h))
  · right
    rw [pow_succ]
    exact (congrArg (N ^ m * ·) (et.trans h).symm).trans (mul_inv_cancel _)

end Surfaces.Eff
