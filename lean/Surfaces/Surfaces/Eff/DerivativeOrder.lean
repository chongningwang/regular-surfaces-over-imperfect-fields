/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PositivePicard

/-! # Orders of coordinate derivations

A p-basis consists of functions regular in codimension one. Each dual
derivation has poles bounded by the determinant divisor. The common
kernel is the base field.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Surfaces.Red.Canonical KaehlerDifferential

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] {E : Type u} [Field E]
  [Algebra E Y.functionField] {p n : ℕ} [ExpChar Y.functionField p]
  {x : Fin n → Y.functionField} {C : SchemeWeilDivisor Y}

theorem DeterminantDivisor.derivation (c : DeterminantDivisor E p x C) (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (bases : LocalBases E Y (Fin n)) {z : Y.functionField}
    (ne : z ∉ Set.range (algebraMap E Y.functionField)) :
    ∃ δ : Derivation E Y.functionField Y.functionField, δ z ≠ 0 ∧
      ∀ (t : CodimensionOnePoint Y) (v : Y.functionField), v ∈ localRing t → δ v ≠ 0 →
        0 ≤ Y.ord (δ v) (t : Y) + C t := by
  have nz := top_ne hp ht c.dimension c.generate
  obtain ⟨b, hb⟩ := differential_basis hp ht c.generate nz
  let d := D E Y.functionField
  have nonzero : d z ≠ 0 := fun eq ↦ ne (Canonical.constants hp ht c.generate nz eq)
  have some_i : ∃ i, b.coord i (d z) ≠ 0 := by
    by_contra! h
    apply nonzero
    apply b.repr.injective
    ext i
    rw [map_zero, Finsupp.zero_apply]
    exact h i
  obtain ⟨i, hi⟩ := some_i
  let δ := (b.coord i).compDer d
  refine ⟨δ, hi, fun t v reg nv ↦ ?_⟩
  have diff : d v = ∑ j, (b.coord j (d v)) • d (x j) := by
    simp only [show d = D E Y.functionField from rfl, ← hb, Module.Basis.coord_apply, b.sum_repr]
  have rel : top E p (Function.update x i v) = (δ v ^ (p - 1)) • top E p x :=
    Canonical.replace ht c.generate diff i
  obtain ⟨y, loc, gen⟩ := bases t
  obtain ⟨r, -, nr, comp, val⟩ := c.compare t y loc gen
  obtain ⟨s, hs, he⟩ := comparison ht loc gen (Function.update x i v) fun j ↦ by
    by_cases h : j = i
    · simpa [h] using reg
    simpa [h] using c.regular t j
  rw [rel, comp, smul_smul, ← mul_pow] at he
  have scalar := smul_left_injective _ (top_ne hp ht c.dimension gen) he
  apply nonneg_of_mul_nonneg_right _ (show 0 < ((p - 1 : ℕ) : ℤ) by omega)
  rw [val, ← Scheme.ord_mul nv nr, ← Scheme.ord_pow, scalar]
  exact regular_order t ((localRing t).pow_mem hs _)

theorem DeterminantDivisor.derivative (c : DeterminantDivisor E p x C) (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (bases : LocalBases E Y (Fin n)) {z : Y.functionField}
    (ne : z ∉ Set.range (algebraMap E Y.functionField)) :
    ∃ a : Y.functionFieldˣ, ∀ (t : CodimensionOnePoint Y) (u v w : Y.functionField),
      u ≠ 0 → v ∈ localRing t → z = u ^ p * v + w ^ p →
      (p : ℤ) * Y.ord u (t : Y) ≤ Y.ord (a : Y.functionField) (t : Y) + C t := by
  obtain ⟨δ, hi, bound⟩ := c.derivation hp ht bases ne
  have kill (w) : δ (w ^ p) = 0 := by
    obtain ⟨s, e⟩ := ht w
    rw [← e, Derivation.map_algebraMap]
  refine ⟨Units.mk0 _ hi, fun t u v w nu reg eq ↦ ?_⟩
  have dz : δ z = u ^ p * δ v := by
    rw [eq, map_add, Derivation.leibniz, kill, kill, smul_zero, add_zero, add_zero, smul_eq_mul]
  have nv : δ v ≠ 0 := fun zero ↦ hi (dz.trans (by rw [zero, mul_zero]))
  have ord := bound t v reg nv
  change (p : ℤ) * Y.ord u (t : Y) ≤ Y.ord (δ z) (t : Y) + C t
  rw [dz, Scheme.ord_mul (pow_ne_zero _ nu) nv, Scheme.ord_pow, add_assoc]
  exact le_add_of_nonneg_right ord

end Surfaces.Eff
