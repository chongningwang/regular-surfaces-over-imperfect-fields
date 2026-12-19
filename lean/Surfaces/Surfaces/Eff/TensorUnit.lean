/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Statements
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-! # Recognizing a line by a tensor inverse

For quasicoherent modules one can check projectivity on affine opens.
Multiplicativity of ranks then gives rank one everywhere.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory Scheme.Modules FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]

theorem finite_of_tensor_unit (e : M ⊗ N ≅ 𝟙_ X.Modules) :
    isFiniteLocallyFree X M := by
  apply (isFiniteLocallyFree_iff_forall_isAffineOpen M).mpr
  intro U hU
  have : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U) M N) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_μ_sectionsFunctor M N hU)
  let i := asIso (Functor.LaxMonoidal.μ (sectionsFunctor U) M N) ≪≫
    (sectionsFunctor U).mapIso e
  have : Module.Invertible Γ(X, U) Γ(M, U) :=
    Module.Invertible.left (N := Γ(N, U)) i.toLinearEquiv
  exact ⟨inferInstance, inferInstance⟩

theorem invertible_of_tensor_unit (e : M ⊗ N ≅ 𝟙_ X.Modules) :
    SheafOfModules.isInvertible X M := by
  let A : FiniteLocallyFreeSheaf X := ⟨M, finite_of_tensor_unit e⟩
  let B : FiniteLocallyFreeSheaf X := ⟨N, finite_of_tensor_unit ((β_ N M) ≪≫ e)⟩
  have inv : SheafOfModules.isInvertible X (A ⊗ B).obj :=
    (SheafOfModules.isInvertible X).prop_of_iso e.symm
      (SheafOfModules.isInvertible_tensorUnit X)
  apply (isInvertible_iff_forall_rank_eq_one A).mpr
  intro x
  have h := (isInvertible_iff_forall_rank_eq_one (A ⊗ B)).mp inv x
  rw [rank_tensor_apply] at h
  exact Nat.dvd_one.mp ⟨_, h.symm⟩

end Surfaces.Eff
