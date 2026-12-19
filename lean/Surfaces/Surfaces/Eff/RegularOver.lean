/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BisectionLower

/-! # Regularity above a point of a curve

A function regular at every point above a base point is regular over
some neighborhood. In particular its field trace is regular there.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {T B : Scheme.{u}}

@[expose] def RegularOver [IsIntegral T] [IsNoetherian T] (f : T ⟶ B)
    (j : CodimensionOnePoint B) (z : T.functionField) : Prop :=
  ∀ i : CodimensionOnePoint T, f i = j → 0 ≤ T.ord z (i : T)

variable [T.Over (Spec (.of k))] [B.Over (Spec (.of k))] [T.IsCurveOver k] [B.IsCurveOver k]
  (f : T ⟶ B) [IsDominant f] [IsFinite f]

include k in
theorem curve_above (j : CodimensionOnePoint B) : ∃ i : CodimensionOnePoint T, f i = j := by
  obtain ⟨x, hx⟩ := f.surjective j
  rcases generic_or_closed k x with gen | cl
  · rw [gen, f.genericPoint_eq_of_isDominant] at hx
    exact (curve_generic_not_closed k (B := B) (hx.symm ▸ codim_closed k j)).elim
  exact ⟨⟨x, closed_codim k cl⟩, hx⟩

include k in
omit [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsDominant f] in
theorem curve_below (i : CodimensionOnePoint T) : IsClosed {f (i : T)} := by
  rw [← Set.image_singleton]
  exact f.isClosedMap _ (codim_closed k i)

variable [IsNoetherian T] [IsNormalScheme T] [IsNoetherian B] [IsNormalScheme B]

theorem regular_over_pull (j : CodimensionOnePoint B) (z : B.functionField) :
    RegularOver f j (f.functionFieldMap.hom z) ↔ 0 ≤ B.ord z (j : B) := by
  constructor
  · intro reg
    obtain ⟨i, ij⟩ := curve_above (k := k) f j
    obtain ⟨e, pos, scale⟩ := order_scale f i j ij
    exact nonneg_of_mul_nonneg_right ((scale z) ▸ reg i ij : 0 ≤ e * B.ord z (j : B)) pos
  intro h i ij
  obtain ⟨e, pos, scale⟩ := order_scale f i j ij
  rw [scale]
  exact mul_nonneg pos.le h

variable {f} {j : CodimensionOnePoint B} {z : T.functionField}

omit [B.Over (Spec (.of k))] [B.IsCurveOver k] in
omit [IsDominant f] [IsNormalScheme T] [AlgebraicGeometry.IsNoetherian B] [IsNormalScheme B] in
theorem RegularOver.neighborhood (reg : RegularOver f j z) :
    ∃ U : B.Opens, (j : B) ∈ U ∧ ∀ i : CodimensionOnePoint T, (i : T) ∈ f ⁻¹ᵁ U →
      0 ≤ T.ord z (i : T) := by
  classical
  obtain ⟨P, ord⟩ := function_divisor z
  let s := P.support.filter (fun i ↦ P i < 0)
  let Z := ⋃ i : s, ({f (i.val : T)} : Set B)
  have cl : IsClosed Z := isClosed_iUnion_of_finite fun i ↦ curve_below (k := k) f i
  refine ⟨⟨Zᶜ, cl.isOpen_compl⟩, ?_, fun i hi ↦ ?_⟩
  · intro mem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp mem
    exact (reg i (Eq.symm hi)).not_gt ((ord i) ▸ (Finset.mem_filter.mp i.property).2)
  by_contra! neg
  have h : P i < 0 := (ord i).trans_lt neg
  have mem : i ∈ s := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h.ne, h⟩
  exact hi (Set.mem_iUnion.mpr ⟨⟨i, mem⟩, rfl⟩)

theorem RegularOver.trace (reg : RegularOver f j z) (pos : 0 < horizontalDegree f) :
    let _ := f.functionFieldMap.hom.toAlgebra
    0 ≤ B.ord (Algebra.trace B.functionField T.functionField z) (j : B) := by
  intro alg
  obtain ⟨U, hj, low⟩ := reg.neighborhood (k := k)
  have : Nonempty U := ⟨_, hj⟩
  obtain ⟨a, rfl⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isIntegrallyClosed
    (U := f ⁻¹ᵁ U) (fun _ _ ↦ inferInstance) low
  obtain ⟨l, ev⟩ := degree_trace f pos
  rw [← ev U a]
  exact Scheme.ord_germToFunctionField_nonneg _ hj

end Surfaces.Eff
