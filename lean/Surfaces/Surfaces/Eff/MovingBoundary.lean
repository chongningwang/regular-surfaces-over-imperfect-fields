/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CoordinateExtension

/-! # Variation of the determinant on a finite height-one witness

A tuple can already be chosen from the original witness field. Vary it
using the full algebraic field of constants in the normalized function
field, which can be larger. A nonzero moving part follows from a pole.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Surfaces.Red.Canonical
open scoped TensorProduct

variable {k K E : Type u} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [IsIntegrallyClosedIn k E] [Algebra.IsIntegral k K]
  {Y : Scheme.{u}} [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
  [Y.Over (Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
  [Algebra E Y.functionField] [Algebra k Y.functionField]
  [IsScalarTower k K Y.functionField] [IsScalarTower k E Y.functionField]
  {p n : ℕ} [ExpChar Y.functionField p] {C M F : SchemeWeilDivisor Y}

theorem DeterminantDivisor.moving {x : Fin n → Y.functionField}
    (c : DeterminantDivisor E p x C)
    (cx : Set.range x ⊆ Set.range (algebraMap K Y.functionField))
    (hp : 1 < p) (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (bases : LocalBases E Y (Fin n))
    (bad : ¬ _root_.IsReduced (K ⊗[k] E)) (fixed : Fixed C F) (eq : C = M + F) :
    M ≠ 0 := by
  let H := algebraicClosure k Y.functionField
  let j : K →ₐ[k] H := (IsScalarTower.toAlgHom k K Y.functionField).codRestrict H.toSubalgebra
    (fun z ↦ mem_algebraicClosure_iff'.mpr
      ((Algebra.IsIntegral.isIntegral z).map (IsScalarTower.toAlgHom k K Y.functionField)))
  have big (i) : x i ∈ Set.range (algebraMap H Y.functionField) := by
    obtain ⟨z, hz⟩ := cx (Set.mem_range_self i)
    exact ⟨j z, hz⟩
  have nb : ¬ _root_.IsReduced (H ⊗[k] E) := by
    intro h
    let l := (Algebra.TensorProduct.map j (AlgHom.id k E)).toRingHom
    exact bad (isReduced_of_injective l
      (Module.Flat.rTensor_preserves_injective_linearMap j.toLinearMap j.injective))
  have nz := top_ne hp ht c.dimension c.generate
  obtain ⟨y, a, cy, nc, change⟩ := variation hp ht c.generate nz nb big
  have pole : ∃ t : CodimensionOnePoint Y, Y.ord a (t : Y) < 0 := by
    by_contra! no
    have alg : a ∈ H := by
      apply (constant_criterion (k := k) (K := K) a).mpr
      intro t
      have := IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
      exact Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (no t)
    exact nc ⟨⟨a, alg⟩, rfl⟩
  have reg (t : CodimensionOnePoint Y) (i) : y i ∈ localRing t := by
    obtain ⟨z, hz⟩ := cy i
    rw [← hz]
    exact (constant_criterion (k := k) (K := K) _).mp z.property t
  intro hz
  exact moves hp ht bases c.compare nz reg change pole fixed (by rw [eq, hz, zero_add])

/-- A positive movable summand or a geometrically reduced starting point. -/
@[expose] def MovingBoundary {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    (C : SchemeWeilDivisor Y) : Prop :=
  ∃ M F, C = M + F ∧ Movable M ∧ M ≠ 0 ∧ Fixed C F

omit [IsNormalScheme Y] in
theorem MovingBoundary.ne (b : MovingBoundary C) : C ≠ 0 := by
  obtain ⟨M, F, eq, mov, ne, fixed⟩ := b
  intro e
  exact ne (le_antisymm ((le_add_of_nonneg_right fixed.1).trans_eq (eq.symm.trans e)) mov.1)

theorem determinant_correction [ExpChar E p] [FiniteDimensional E Y.functionField]
    (hp : 1 < p) (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (dim : Module.finrank E Y.functionField = p ^ n)
    (bases : LocalBases E Y (Fin n)) (gen :
      IntermediateField.adjoin E (Set.range (algebraMap K Y.functionField)) = ⊤)
    {D : SchemeWeilDivisor Y} (dual : FiniteDuality E D) :
    ∃ (C : SchemeWeilDivisor Y) (u : Additive Y.functionFieldˣ) (x : Fin n → Y.functionField),
      0 ≤ C ∧ D + (p - 1) • C = (orders Y).principalDivisor u ∧
      Set.range x ⊆ Set.range (algebraMap K Y.functionField) ∧ DeterminantDivisor E p x C ∧
      (¬ _root_.IsReduced (K ⊗[k] E) → MovingBoundary C) := by
  obtain ⟨x, cx, g⟩ := generators hp ht dim.le (Set.range_nonempty _) gen
  have gx : Algebra.adjoin E (Set.range x) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z), g]
    rfl
  have reg (t : CodimensionOnePoint Y) (i) : x i ∈ localRing t := by
    obtain ⟨z, hz⟩ := cx (Set.mem_range_self i)
    rw [← hz]
    obtain ⟨a, ha⟩ := constant_lift (𝟙 Y) (Y ↘ Spec (.of K)) (Category.id_comp _) (t : Y) z
    exact ⟨Scheme.Hom.stalkMap (𝟙 Y) (t : Y) a, ha⟩
  have rel := relative_of_duality hp ht bases (fun _ h ↦ top_ne hp ht dim h) dual
  obtain ⟨C, u, pos, eq, loc⟩ := correction hp ht bases rel x gx reg (top_ne hp ht dim gx)
  have det : DeterminantDivisor E p x C := ⟨dim, gx, reg, loc⟩
  refine ⟨C, u, x, pos, eq, cx, det, fun bad ↦ ?_⟩
  obtain ⟨M, F, split, mov, fixed⟩ := Canonical.split pos
  exact ⟨M, F, split, mov, det.moving cx hp ht bases bad fixed split, fixed⟩

end Surfaces.Eff
