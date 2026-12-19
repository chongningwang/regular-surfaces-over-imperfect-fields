/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.ClassGroups.OddClasses

/-! # Removing the purely inseparable part of a curve cover -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

/-- The inclusion of the normalized separable subcover into the full normalization
satisfies the odd power condition in odd exponential characteristic. -/
theorem odd_normalization (R E L B : Type u) [CommRing R] [Field E] [Field L] [CommRing B]
    [Algebra R E] [Algebra E L] [Algebra R L] [IsScalarTower R E L]
    [Algebra R B] [Algebra B L] [IsScalarTower R B L] [IsIntegralClosure B R L]
    [IsPurelyInseparable E L] {p : ℕ} [ExpChar E p] (hp : Odd p) :
    ∃ f : integralClosure R E →+* B, Function.Injective f ∧ OddPowers f := by
  let g := IsScalarTower.toAlgHom R E L
  let j : integralClosure R E →ₐ[R] integralClosure R L :=
    (g.comp (integralClosure R E).val).codRestrict _ fun a ↦ a.property.map g
  let e := IsIntegralClosure.equiv R (integralClosure R L) L B
  let f := (e.toAlgHom.comp j).toRingHom
  have comm (a : integralClosure R E) :
      algebraMap B L (f a) = algebraMap E L a.val :=
    IsIntegralClosure.algebraMap_equiv R _ L B (j a)
  refine ⟨f, ?_, fun b ↦ ?_⟩
  · intro a c h
    apply Subtype.ext
    apply (algebraMap E L).injective
    rw [← comm, ← comm, h]
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem E p (algebraMap B L b)
  have int : IsIntegral R y := by
    apply IsIntegral.tower_bot (algebraMap E L).injective
    rw [hy, ← map_pow]
    exact IsIntegralClosure.isIntegral_iff (A := B) |>.mpr ⟨_, rfl⟩
  refine ⟨p ^ n, hp.pow, ⟨y, int⟩, ?_⟩
  apply IsIntegralClosure.algebraMap_injective B R L
  rw [comm, map_pow]
  exact hy

open Polynomial

/-- The remaining class group problem for normalizations of the affine line
in finite separable field extensions. -/
@[expose] def SeparableClasses (K : Type u) [Field K] : Prop :=
  ∀ (E : Type u) [Field E] [Algebra K[X] E] [Algebra (FractionRing K[X]) E]
    [IsScalarTower K[X] (FractionRing K[X]) E] [FiniteDimensional (FractionRing K[X]) E]
    [Algebra.IsSeparable (FractionRing K[X]) E],
    Finite (ClassGroup (integralClosure K[X] E) ⧸
      (powMonoidHom (α := ClassGroup (integralClosure K[X] E)) 2).range)

/-- One can discard the purely inseparable part before taking integral closure. -/
theorem SeparableClasses.finite_normalization {K : Type u} [Field K] {p : ℕ} [ExpChar K p]
    (fin : SeparableClasses K) (hp : Odd p) (L B : Type u) [Field L] [CommRing B]
    [Algebra K[X] L] [Algebra (FractionRing K[X]) L]
    [IsScalarTower K[X] (FractionRing K[X]) L] [FiniteDimensional (FractionRing K[X]) L]
    [Algebra K[X] B] [Algebra B L] [IsScalarTower K[X] B L] [IsIntegralClosure B K[X] L]
    [IsDedekindDomain B] :
    Finite (ClassGroup B ⧸ (powMonoidHom (α := ClassGroup B) 2).range) := by
  let F := FractionRing K[X]
  let E := separableClosure F L
  have : ExpChar E p := expChar_of_injective_ringHom
    ((algebraMap K[X] E).comp (algebraMap K K[X])).injective p
  have : IsScalarTower K[X] E L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply K[X] F L, IsScalarTower.algebraMap_apply K[X] F E,
      ← IsScalarTower.algebraMap_apply F E L]
  obtain ⟨f, hi, ho⟩ := odd_normalization K[X] E L B hp
  exact ho.finite_classes hi (fin E)

attribute [local instance] FractionRing.liftAlgebra

/-- Pass to the maximal separable intermediate field in the function field. -/
theorem SeparableClasses.finite_cover {K : Type u} [Field K] {p : ℕ} [ExpChar K p]
    (fin : SeparableClasses K) (hp : Odd p) (B : Type u) [CommRing B] [IsDedekindDomain B]
    (g : K[X] →+* B) (inj : Function.Injective g) (fg : g.Finite) :
    Finite (ClassGroup B ⧸ (powMonoidHom (α := ClassGroup B) 2).range) := by
  let := g.toAlgebra
  have : Module.Finite K[X] B := fg
  have : Module.IsTorsionFree K[X] B := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  let L := FractionRing B
  have : IsIntegralClosure B K[X] L := IsIntegralClosure.of_isIntegrallyClosed B K[X] L
  exact fin.finite_normalization hp L B

end Surfaces.Red.Kummer
