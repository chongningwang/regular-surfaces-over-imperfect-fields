/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CyclicProjection

/-! # Integral weight projections for cyclic algebras

A local generator differs from the rational generator by a scalar.
Multiplying by its inverse powers extracts integral coordinates from a
functional. Their weighted sum realizes the relative dual as the ring itself.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Canonical

namespace Twist

variable {E F : Type*} [Field E] [Field F] [Algebra E F] {p : ℕ} {z : F}
  {π : F →ₗ[E] E}

theorem Projection.chart (h : Projection E p z π) (hp : 1 < p)
    {A : Type*} [CommRing A] [Algebra A E] [Algebra A F] [IsScalarTower A E F]
    (v : E) (pow : ∃ a : A, algebraMap A F a = (z / algebraMap E F v) ^ p) :
    IntegralDual (Algebra.adjoin A {z / algebraMap E F v}).toSubring π := by
  let w := z / algebraMap E F v
  let R := Algebra.adjoin A {w}
  intro y hy
  have mem : y ∈ Algebra.adjoin A (Set.range (fun _ : Fin 1 ↦ w)) := by
    rw [Set.range_const]
    exact hy
  have sp := span_powers (fun _ : Fin 1 ↦ w) hp (fun _ ↦ pow) mem
  clear hy mem
  change algebraMap E F (π y) ∈ R
  induction sp using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [mon, Fin.prod_univ_one]
    by_cases e : (i 0).val = 0
    · rw [e, pow_zero, h.one, map_one]
      exact R.one_mem
    have eq : w ^ (i 0).val = (v⁻¹ ^ (i 0).val) • z ^ (i 0).val := by
      rw [Algebra.smul_def, map_pow, map_inv₀, ← mul_pow, ← div_eq_inv_mul]
    rw [eq, map_smul, h.zero _ (Nat.pos_of_ne_zero e) (i 0).isLt, smul_zero, map_zero]
    exact R.zero_mem
  | zero => rw [map_zero, map_zero]; exact R.zero_mem
  | add a b _ _ ha hb => rw [map_add, map_add]; exact R.add_mem ha hb
  | smul a x _ hx =>
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A E F, ← Algebra.smul_def,
      map_smul, smul_eq_mul, map_mul, ← IsScalarTower.algebraMap_apply A E F]
    exact R.mul_mem (R.algebraMap_mem _) hx

/-- The weight-zero pairing and a unit generator on a subring. -/
structure LocalProjection (B : Subring F) (z : F) (π : F →ₗ[E] E) : Prop where
  regular : IntegralDual B π
  generator : ∃ v : E, v ≠ 0 ∧ z / algebraMap E F v ∈ B ∧ (z / algebraMap E F v)⁻¹ ∈ B

namespace LocalProjection

variable {B : Subring F}

theorem weight (h : LocalProjection B z π) {x : F}
    (reg : ∀ y ∈ B, algebraMap E F (π (x * y)) ∈ B) (i : ℕ) :
    algebraMap E F (π (x / z ^ i)) * z ^ i ∈ B := by
  obtain ⟨v, nz, m, n⟩ := h.generator
  have H := B.mul_mem (reg _ (B.pow_mem n i)) (B.pow_mem m i)
  have eq : x * (z / algebraMap E F v)⁻¹ ^ i = v ^ i • (x / z ^ i) := by
    rw [Algebra.smul_def, map_pow, inv_pow, div_pow, inv_div]
    ring
  rw [eq, map_smul, smul_eq_mul, map_mul, map_pow, div_pow] at H
  have ne := pow_ne_zero i ((map_ne_zero_iff _ (algebraMap E F).injective).mpr nz)
  rwa [mul_comm ((algebraMap E F v) ^ i), mul_assoc, mul_div_cancel₀ _ ne] at H

theorem component (h : LocalProjection B z π) {x : F} (hx : x ∈ B) (i : ℕ) :
    algebraMap E F (π (x / z ^ i)) * z ^ i ∈ B :=
  h.weight (fun _ hy ↦ h.regular _ (B.mul_mem hx hy)) i

theorem self_dual (h : LocalProjection B z π) (proj : Projection E p z π)
    {φ : F →ₗ[E] E} {x : F} (e : ∀ y, φ y = π (x * y)) :
    IntegralDual B φ ↔ x ∈ B := by
  constructor
  · intro reg
    have all (i : ℕ) : algebraMap E F (π (x / z ^ i)) * z ^ i ∈ B :=
      h.weight (fun y hy ↦ by rw [← e]; exact reg _ hy) i
    rw [← proj.expand x]
    exact B.sum_mem fun i _ ↦ all i
  intro hx y hy
  rw [e]
  exact h.regular _ (B.mul_mem hx hy)

end LocalProjection

end Twist

end Surfaces.Eff
