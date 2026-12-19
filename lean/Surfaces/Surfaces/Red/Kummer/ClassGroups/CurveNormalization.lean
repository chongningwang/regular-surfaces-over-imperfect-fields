/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.ClassGroups.SeparableClasses
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import Mathlib.RingTheory.KrullDimension.Zero

/-! # Noether normalization of the generic curve -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

open Polynomial

/-- An affine Dedekind domain over a field is a field or a finite cover of the line. -/
theorem curve_normalization (K B : Type u) [Field K] [CommRing B] [IsDedekindDomain B]
    [Algebra K B] [Algebra.FiniteType K B] :
    IsField B ∨ ∃ g : K[X] →ₐ[K] B, Function.Injective g ∧ g.Finite := by
  obtain ⟨n, f, hi, hf⟩ := exists_finite_inj_algHom_of_fg K B
  have dim := TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
    f.toRingHom hi hf.to_isIntegral
  rw [Nat.card_fin] at dim
  have hn : n ≤ 1 := by
    have h : Ring.KrullDimLE 1 B := Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr
      fun _ ↦ Ring.DimensionLEOne.maximalOfPrime
    have le := Ring.krullDimLE_iff.mp h
    rw [dim] at le
    exact_mod_cast le
  rcases Nat.eq_zero_or_pos n with h | h
  · have : Ring.KrullDimLE 0 B := Ring.krullDimLE_iff.mpr (by rw [dim, h])
    exact .inl Ring.KrullDimLE.isField_of_isDomain
  have : n = 1 := le_antisymm hn h
  subst n
  let e := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm
  exact .inr ⟨f.comp e.toAlgHom, hi.comp e.injective,
    hf.comp (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)⟩

variable {k : Type u} [Field k]

/-- The separable test concerns only actual finite-type affine curves. -/
theorem CurveClasses.separable (fin : CurveClasses k) :
    SeparableClasses (FractionRing k[X]) := by
  intro E _ _ _ _ _ _
  let K := FractionRing k[X]
  let C : Type u := integralClosure K[X] E
  have : Module.Finite K[X] C := IsIntegralClosure.finite K[X] (FractionRing K[X]) E C
  let := ((algebraMap K[X] C).comp (algebraMap K K[X])).toAlgebra
  have : IsScalarTower K K[X] C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have ft : Algebra.FiniteType K C :=
    Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  exact fin C (algebraMap K C) (RingHom.finiteType_algebraMap.mpr ft)

/-- In odd exponential characteristic it suffices to treat finite separable
extensions of the two-variable rational function field. -/
theorem curve_classes_iff_separable {p : ℕ} [ExpChar k p] (hp : Odd p) :
    CurveClasses k ↔ SeparableClasses (FractionRing k[X]) := by
  refine ⟨CurveClasses.separable, fun fin B _ _ f ft ↦ ?_⟩
  let K := FractionRing k[X]
  let := f.toAlgebra
  have : Algebra.FiniteType K B := ft
  rcases curve_normalization K B with field | ⟨g, hi, hf⟩
  · have := field.isPrincipalIdealRing
    infer_instance
  have : ExpChar K p := expChar_of_injective_ringHom (algebraMap k K).injective p
  exact fin.finite_cover hp B g.toRingHom hi hf

end Surfaces.Red.Kummer
