/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.FiniteMap

/-! # A dominant finite height-one map onto a normal scheme is a homeomorphism -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules SchemeWeilDivisor Opposite

namespace Surfaces.Red.Canonical

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNormalScheme X]
  (f : Y ⟶ X) [IsDominant f] [IsFinite f] {p : ℕ}

theorem affine_height (hp : 0 < p) (height : ∀ t, Frobenius.HeightOne p (f.stalkMap t).hom)
    {U : X.Opens} [Nonempty U] (hu : IsAffineOpen U) :
    Frobenius.HeightOne p (f.app U).hom := by
  let V := f ⁻¹ᵁ U
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := (f.app U).hom.toAlgebra
  have := functionField_isFractionRing_of_isAffineOpen X U hu
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hu
  have : Module.Finite Γ(X, U) Γ(Y, V) := f.finite_app U hu
  let _ := ((algebraMap Γ(Y, V) Y.functionField).comp (algebraMap Γ(X, U) Γ(Y, V))).toAlgebra
  have : IsScalarTower Γ(X, U) Γ(Y, V) Y.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(X, U) X.functionField Y.functionField := .of_algebraMap_eq fun a ↦
    (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) a).symm
  intro b
  obtain ⟨c, hc⟩ := (height_at f hp (genericPoint Y) height).2
    (algebraMap Γ(Y, V) Y.functionField b)
  rw [← map_pow] at hc
  obtain ⟨a, ha⟩ := (integral_preimage (A := Γ(X, U)) (B := Γ(Y, V)) c).mp
    ⟨b ^ p, hc.symm⟩
  refine ⟨a, Y.germToFunctionField_injective V ?_⟩
  exact (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) a).symm.trans
    ((congrArg (algebraMap X.functionField Y.functionField) ha).trans hc)

theorem height_homeomorph (hp : 0 < p)
    (height : ∀ t, Frobenius.HeightOne p (f.stalkMap t).hom) : IsHomeomorph f := by
  have spec (x y : Y) (e : f x = f y) : x ⤳ y := by
    rw [specializes_iff_forall_open]
    intro W hw hy
    obtain ⟨_, ⟨U, hu, rfl⟩, h, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (f y)) isOpen_univ
    replace hu : IsAffineOpen U := hu
    have : Nonempty U := ⟨⟨_, h⟩⟩
    obtain ⟨b, sub, mem⟩ := (hu.preimage f).exists_basicOpen_le
      (V := ⟨W, hw⟩) ⟨y, hy⟩ h
    obtain ⟨a, ha⟩ := affine_height f hp height hu b
    have eq : f ⁻¹ᵁ X.basicOpen a = Y.basicOpen b := by
      rw [Scheme.preimage_basicOpen, show f.app U a = b ^ p from ha, Scheme.basicOpen_pow _ _ hp]
    apply sub
    rw [← eq] at mem ⊢
    exact (show f x ∈ X.basicOpen a from e.symm ▸ (show f y ∈ X.basicOpen a from mem))
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨f.continuous, f.isClosedMap, fun x y e ↦ ((spec x y e).antisymm (spec y x e.symm)).eq, ?_⟩
  rw [← Set.range_eq_univ, ← f.isClosedMap.isClosed_range.closure_eq]
  exact (IsDominant.denseRange (f := f)).closure_range

end Surfaces.Red.Canonical
