/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DifferentialSpan
public import Surfaces.Red.Canonical.Generic

/-! # A pole relation over a height-one field extension

Write an integral element of the compositum in a basis of the
constant extension. Its p-th power gives a regular weighted sum
of p-th powers even when one of the coefficients has a pole.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Module

variable {k E K L : Type u} [Field k] [Field E] [Field K] [Field L]
  [Algebra k E] [Algebra k K] [Algebra E L] [Algebra K L] [Algebra k L]
  [IsScalarTower k E L] [IsScalarTower k K L] {p : ℕ} {ι : Type*} [Fintype ι]

/-- The coefficients of a relation in the ring of rational functions. -/
@[expose] noncomputable def powerSum (p : ℕ) (z : ι → E) : (ι → k) →ₗ[k] E where
  toFun a := ∑ i, a i • z i ^ p
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, smul_smul]

theorem compositum_sum [Algebra.IsAlgebraic E L]
    (gen : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤) (y : L) :
    ∃ (ι : Type u) (_ : Fintype ι) (u : ι → K) (z : ι → E),
      LinearIndependent k u ∧ ∑ i, z i • algebraMap K L (u i) = y := by
  classical
  let b := Free.chooseBasis k K
  let a := (algebraMap K L) ∘ b
  have span : Submodule.span E (Set.range a) = ⊤ := by
    have le : Set.range (algebraMap K L) ⊆ Submodule.span E (Set.range a) := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; trivial
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact Submodule.subset_span (Set.mem_range_self i)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k K L,
          IsScalarTower.algebraMap_apply k E L, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ hx
    have sub : Submonoid.closure (Set.range (algebraMap K L)) ≤
        (algebraMap K L).range.toSubmonoid :=
      Submonoid.closure_le.mpr (fun _ h ↦ h)
    have eq := Algebra.adjoin_eq_span_of_subset E (s := Set.range (algebraMap K L))
      (fun _ h ↦ Submodule.subset_span (sub h))
    have inc := Submodule.span_le.mpr le
    rw [← eq, ← IntermediateField.adjoin_toSubalgebra, gen] at inc
    exact top_unique inc
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show y ∈ Submodule.span E (Set.range a) by rw [span]; trivial)
  refine ⟨c.support, inferInstance, b ∘ Subtype.val, c ∘ Subtype.val,
    b.linearIndependent.comp _ Subtype.val_injective, ?_⟩
  exact (Finset.sum_attach c.support (fun i ↦ c i • a i)).trans e

theorem power_independent [ExpChar K p] (u : ι → K) (ind : LinearIndependent k u)
    {a : ι → k} (e : ∀ i, algebraMap k K (a i) = u i ^ p) : PowerIndependent p a := by
  intro c eq
  have zero : (∑ i, c i • u i) ^ p = 0 := by
    simpa only [sum_pow_char, Algebra.smul_def, mul_pow, map_sum, map_mul, map_pow,
      e, map_zero] using congrArg (algebraMap k K) eq
  exact Fintype.linearIndependent_iff.mp ind c (eq_zero_of_pow_eq_zero zero)

theorem compositum_pow [ExpChar L p] {a : ι → k} {u : ι → K}
    (e : ∀ i, algebraMap k K (a i) = u i ^ p) (z : ι → E) :
    (∑ i, z i • algebraMap K L (u i)) ^ p = algebraMap E L (powerSum p z a) := by
  change _ = algebraMap E L (∑ i, a i • z i ^ p)
  simp only [sum_pow_char, Algebra.smul_def, map_sum, map_mul, map_pow, mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [← IsScalarTower.algebraMap_apply k E L, IsScalarTower.algebraMap_apply k K L,
    e, map_pow, mul_comm]

end Surfaces.Eff
