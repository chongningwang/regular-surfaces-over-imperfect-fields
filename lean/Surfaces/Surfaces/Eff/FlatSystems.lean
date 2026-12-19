/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DoubleCoordinate

/-! # No vertical zeros in an anticanonical linear system

Every nonzero effective divisor orthogonal to the canonical class
avoids vertical components. The same applies to any multiple.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Canonical

scoped instance model_normal {k : Type u} [Field k] (A : Model k) : IsNormalScheme A.X := by
  have := A.regular.regularScheme
  infer_instance

variable {k : Type u} [Field k] {A : Model k} {r : NegativeRuling k A.X A.K}
  {D P : SchemeWeilDivisor A.X} {i : CodimensionOnePoint A.X}

namespace FlatRuling

variable (a : FlatRuling A r) (cl : IsClosed {r.g (i : A.X)})

include a

theorem orthogonal (num : NumTrivial k A.X (A.regular.line (A.K + D))) :
    A.regular.pairing D A.K = 0 := by
  have := numTrivial_pair A.regular num A.K
  rwa [map_add, LinearMap.add_apply, a.exception.2.1, zero_add] at this

theorem no_vertical (eff : ∀ i, 0 ≤ D i) (orth : A.regular.pairing D A.K = 0)
    (cl : IsClosed {r.g (i : A.X)}) : D i = 0 := by
  by_contra ne
  have h : 0 < A.regular.pairing D (-A.K) := by
    rw [expand_left]
    apply Finset.sum_pos' (fun j _ ↦ mul_nonneg (eff j) (a.nef j))
    refine ⟨i, Finsupp.mem_support_iff.mpr ne, mul_pos ((eff i).lt_of_ne (Ne.symm ne)) ?_⟩
    rw [map_neg]
    exact neg_pos.mpr (a.minimal.prime cl).1
  rw [map_neg, orth, neg_zero] at h
  exact lt_irrefl _ h

omit a in
theorem member (orth : A.regular.pairing D A.K = 0)
    {x : A.X.functionField} (sec : InSystem D x) (nz : x ≠ 0) :
    ∃ H : SchemeWeilDivisor A.X, (∀ j, 0 ≤ H j) ∧ A.regular.pairing H A.K = 0 ∧
      ∀ j : CodimensionOnePoint A.X, H j = A.X.ord x (j : A.X) + D j := by
  obtain ⟨P, line, ord⟩ := principal_order A.regular (Units.mk0 _ nz)
  have z := numTrivial_pair A.regular
    (show NumTrivial k A.X (A.regular.line P) by rw [line]; exact numTrivial_one) A.K
  exact ⟨P + D, fun j ↦ by rw [Finsupp.add_apply, ord]; exact sec nz j,
    by rw [map_add, LinearMap.add_apply, z, orth, zero_add],
    fun j ↦ by rw [Finsupp.add_apply, ord]; rfl⟩

theorem order_zero (eff : ∀ i, 0 ≤ D i) (orth : A.regular.pairing D A.K = 0)
    {x : A.X.functionField} (sec : InSystem D x) (cl : IsClosed {r.g (i : A.X)}) :
    A.X.ord x (i : A.X) = 0 := by
  by_cases nz : x = 0
  · simp [nz, Scheme.ord_zero]
  obtain ⟨H, he, ho, eq⟩ := member orth sec nz
  have z := eq i
  rwa [a.no_vertical he ho cl, a.no_vertical eff orth cl, add_zero, eq_comm] at z

omit a in
theorem ratio (orth : A.regular.pairing D A.K = 0)
    {x y : A.X.functionField} (sx : InSystem D x) (sy : InSystem D y) (ny : y ≠ 0) :
    ∃ H, (∀ i, 0 ≤ H i) ∧ A.regular.pairing H A.K = 0 ∧ InSystem H (x / y) := by
  obtain ⟨H, he, ho, eq⟩ := member orth sy ny
  refine ⟨H, he, ho, fun nz i ↦ ?_⟩
  have nx : x ≠ 0 := left_ne_zero_of_mul (div_eq_mul_inv x y ▸ nz)
  rw [Scheme.ord_div _ nx ny, eq]
  have := sx nx i
  omega

end FlatRuling

end Surfaces.Eff
