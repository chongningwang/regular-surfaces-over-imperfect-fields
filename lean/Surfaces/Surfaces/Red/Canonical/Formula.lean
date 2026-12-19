/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Dependence
public import Surfaces.Red.Canonical.Moving
public import Surfaces.Red.Canonical.Stalks
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.Regular

/-! # Canonical divisor formula for finite height-one extensions -/

public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Surfaces.Red.Canonical

universe u

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]

/-- The conclusions of the base-change formula used in the surface argument. -/
@[expose] def Conclusion (p : ℕ) (pull KY : SchemeWeilDivisor Y) (bad : Prop) : Prop :=
  ∃ M F : SchemeWeilDivisor Y, Movable M ∧ Fixed (M + F) F ∧
    (orders Y).LinearlyEquivalent (KY + (p - 1) • (M + F)) pull ∧ (bad → M ≠ 0)

variable {k K E : Type u} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [IsIntegrallyClosedIn k E] [Algebra.IsIntegral k K]
  {p n : ℕ}

theorem closed_upstairs {L : Type u} [Field L] [Algebra K L] [Algebra E L]
    [Algebra k L] [IsScalarTower k K L] [IsScalarTower k E L] [ExpChar L p]
    (ht : Frobenius.HeightOne p (algebraMap E L))
    (roots : ∀ c : k, ∃ b : K, b ^ p = algebraMap k K c) : IsIntegrallyClosedIn K L := by
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap K L).injective, ?_⟩
  intro z hz
  obtain ⟨e, he⟩ := ht z
  let j := IsScalarTower.toAlgHom k E L
  have hi : _root_.IsIntegral k e := (isIntegral_algHom_iff j j.injective).mp
    (he.symm ▸ (isIntegral_trans z hz : _root_.IsIntegral k z).pow p)
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hi
  obtain ⟨b, hb⟩ := roots c
  refine ⟨b, (frobenius L p).injective ?_⟩
  change algebraMap K L b ^ p = z ^ p
  rw [← map_pow, hb, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k E L,
    hc, he]

section Abstract

variable [Algebra K Y.functionField] [Algebra E Y.functionField] [Algebra k Y.functionField]
  [IsScalarTower k K Y.functionField] [IsScalarTower k E Y.functionField] [ExpChar E p]

theorem formula_from_constants (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (dim : Module.finrank E Y.functionField = p ^ n)
    (bases : LocalBases E Y (Fin n))
    (gen : IntermediateField.adjoin E (Set.range (algebraMap K Y.functionField)) = ⊤)
    (reg : ∀ {z}, z ∈ Set.range (algebraMap K Y.functionField) →
      ∀ t : CodimensionOnePoint Y, z ∈ localRing t)
    (poles : ∀ a, a ∉ Set.range (algebraMap K Y.functionField) →
      ∃ t : CodimensionOnePoint Y, Y.ord a (t : Y) < 0)
    {pull KY : SchemeWeilDivisor Y} (dual : Relative E (KY - pull)) :
    Conclusion p pull KY (¬ _root_.IsReduced (K ⊗[k] E)) := by
  have := expChar_of_injective_algebraMap (algebraMap E Y.functionField).injective p
  have : FiniteDimensional E Y.functionField :=
    Module.finite_of_finrank_pos (dim.symm ▸ pow_pos (by omega) _)
  obtain ⟨x, cx, g⟩ := generators hp ht dim.le (Set.range_nonempty _) gen
  have gx : Algebra.adjoin E (Set.range x) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z), g]
    rfl
  have nz := top_ne hp ht dim gx
  obtain ⟨C, u, pos, eq, loc⟩ := correction hp ht bases dual x gx
    (fun t i ↦ reg (cx (Set.mem_range_self i)) t) nz
  obtain ⟨M, F, rfl, mov, fixed⟩ := split pos
  refine ⟨M, F, mov, fixed, (orders Y).linearlyEquivalent_iff_exists_principalDivisor.mpr
    ⟨u, by rw [← eq]; abel⟩, ?_⟩
  intro bad
  obtain ⟨y, a, cy, nc, change⟩ := variation hp ht gx nz bad
    (fun i ↦ cx (Set.mem_range_self i))
  have pole := poles a nc
  exact fun hz ↦ moves hp ht bases loc nz (fun t i ↦ reg (cy i) t) change pole fixed
    (by rw [hz, zero_add])

end Abstract

variable [Y.Over (Spec (.of K))] [IsNormalScheme Y] [IsProper (Y ↘ Spec (.of K))]
  [Algebra E Y.functionField] [Algebra k Y.functionField]
  [IsScalarTower k K Y.functionField] [IsScalarTower k E Y.functionField] [ExpChar E p]

/-- Compute the correction from finite duality, and detect its moving part by
varying the tuple of constants when the generic tensor product is nonreduced. -/
theorem formula (hp : 1 < p) (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (roots : ∀ c : k, ∃ b : K, b ^ p = algebraMap k K c)
    (dim : Module.finrank E Y.functionField = p ^ n)
    (bases : LocalBases E Y (Fin n))
    (gen : IntermediateField.adjoin E (Set.range (algebraMap K Y.functionField)) = ⊤)
    {pull KY : SchemeWeilDivisor Y} (dual : Relative E (KY - pull)) :
    Conclusion p pull KY (¬ _root_.IsReduced (K ⊗[k] E)) := by
  have := expChar_of_injective_algebraMap (algebraMap E Y.functionField).injective p
  have reg {z} (hz : z ∈ Set.range (algebraMap K Y.functionField))
      (t : CodimensionOnePoint Y) : z ∈ localRing t := by
    obtain ⟨c, rfl⟩ := hz
    exact ⟨algebraMap K (Y.presheaf.stalk (t : Y)) c,
      (IsScalarTower.algebraMap_apply K (Y.presheaf.stalk (t : Y)) Y.functionField c).symm⟩
  refine formula_from_constants hp ht dim bases gen reg ?_ dual
  intro a nc
  by_contra! no
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  obtain ⟨b, hb⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isIntegrallyClosed
    (X := Y) (U := ⊤) (fun _ _ ↦ inferInstance) (fun t _ ↦ no t)
  have closed := closed_upstairs ht roots
  obtain ⟨c, hc⟩ := (Y.baseRingToGlobalSections_bijective_of_isIntegrallyClosedIn K closed).2 b
  exact nc ⟨c, (Scheme.baseRingToFunctionField_apply K Y c).trans
    ((congrArg (Y.germToFunctionField ⊤).hom hc).trans hb)⟩

end Surfaces.Red.Canonical
