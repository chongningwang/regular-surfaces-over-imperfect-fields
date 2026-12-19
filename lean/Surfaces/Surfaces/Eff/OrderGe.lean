/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FlatSystems

/-! # Order estimates allowing the zero function

The order convention for zero in the underlying library is zero.
The conditional predicate below treats it as satisfying every lower
bound, as needed for finite sums and linear relations.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Canonical

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] {x y : X.functionField}
  {m n : ℤ} {i : CodimensionOnePoint X}

@[expose] def OrderGe (i : CodimensionOnePoint X) (n : ℤ) (x : X.functionField) : Prop :=
  x ≠ 0 → n ≤ X.ord x (i : X)

namespace OrderGe

theorem zero (i : CodimensionOnePoint X) (n : ℤ) : OrderGe i n 0 := fun z ↦ (z rfl).elim

theorem of_le (le : n ≤ X.ord x (i : X)) : OrderGe i n x := fun _ ↦ le

theorem mono (h : OrderGe i n x) (le : m ≤ n) : OrderGe i m x :=
  fun nz ↦ le.trans (h nz)

theorem nonneg (h : OrderGe i 0 x) : 0 ≤ X.ord x (i : X) := by
  by_cases e : x = 0
  · simp [e, Scheme.ord_zero]
  exact h e

theorem unit (h : OrderGe i n x) (n₀ : 0 < n) (ord : X.ord x (i : X) = 0) : x = 0 := by
  by_contra ne
  exact n₀.not_ge ((h ne).trans_eq ord)

theorem neg (h : OrderGe i n x) : OrderGe i n (-x) := by
  intro ne
  rw [Scheme.ord_neg]
  exact h (neg_ne_zero.mp ne)

theorem mul (h : OrderGe i n x) (h' : OrderGe i m y) : OrderGe i (n + m) (x * y) := by
  intro nz
  obtain ⟨a, b⟩ := mul_ne_zero_iff.mp nz
  rw [Scheme.ord_mul a b]
  exact add_le_add (h a) (h' b)

theorem mul_reg (h : OrderGe i n x) (h' : OrderGe i 0 y) : OrderGe i n (x * y) := by
  simpa only [add_zero] using h.mul h'

theorem reg_mul (h : OrderGe i 0 x) (h' : OrderGe i n y) : OrderGe i n (x * y) := by
  simpa only [zero_add] using h.mul h'

variable [IsNormalScheme X]

theorem add (h : OrderGe i n x) (h' : OrderGe i n y) : OrderGe i n (x + y) := by
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  by_cases a : x = 0
  · rwa [a, zero_add]
  by_cases b : y = 0
  · rwa [b, add_zero]
  exact fun nz ↦ (le_min (h a) (h' b)).trans (Scheme.ord_add nz)

theorem sub (h : OrderGe i n x) (h' : OrderGe i n y) : OrderGe i n (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem sum {ι : Type*} {x : ι → X.functionField} {s : Finset ι}
    (h : ∀ j ∈ s, OrderGe i n (x j)) : OrderGe i n (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem mem (h : OrderGe i 0 x) : x ∈ localRing i :=
  (mem_localRing_iff _ _).mpr h.nonneg

theorem cancel_mul (h : OrderGe i n (x * y)) (ny : y ≠ 0) :
    OrderGe i (n - X.ord y (i : X)) x := by
  intro nx
  have le := h (mul_ne_zero nx ny)
  rwa [Scheme.ord_mul nx ny, ← sub_le_iff_le_add] at le

end OrderGe

theorem InSystem.at_order {D : SchemeWeilDivisor X} (h : InSystem D x)
    (i : CodimensionOnePoint X) : OrderGe i (-D i) x := fun ne ↦ by have := h ne i; omega

theorem inSystem_iff {D : SchemeWeilDivisor X} :
    InSystem D x ↔ ∀ i, OrderGe i (-D i) x := by
  exact ⟨fun h i ↦ h.at_order i, fun h ne i ↦ by have := h i ne; omega⟩

end Surfaces.Eff
