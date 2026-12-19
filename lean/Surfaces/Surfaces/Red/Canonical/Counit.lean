/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Glue

/-! # The global trace on the relative divisor sheaf -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules SchemeWeilDivisor Opposite

namespace Surfaces.Red.Canonical

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [Algebra X.functionField Y.functionField] [IsNoetherian Y]
  [∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))]
  {D : SchemeWeilDivisor Y}

/-- A rational trivialization carrying integral forms to the sections of O(D). -/
structure Frame (E : Type u) [Field E] [Algebra E Y.functionField]
    (D : SchemeWeilDivisor Y) where
  τ : (Y.functionField →ₗ[E] E) ≃ₗ[E] Y.functionField
  action : ∀ z φ, τ (φ.comp (LinearMap.mul E _ z)) = z * τ φ
  test : ∀ t : CodimensionOnePoint Y, ∀ φ,
    IntegralDual (localRing t) φ ↔ τ φ = 0 ∨ -D t ≤ Y.ord (τ φ) (t : Y)

theorem frame_exists (h : FiniteDuality X.functionField D) :
    Nonempty (Frame X.functionField D) := by
  obtain ⟨τ, act, test⟩ := h
  refine ⟨τ, act, fun t φ ↦ ?_⟩
  obtain ⟨g, ne, ord, he⟩ := test t
  rw [he]
  by_cases zero : τ φ = 0
  · simp [zero]
  rw [or_iff_right zero, ← ord, neg_le_iff_add_nonneg, add_comm,
    ← Scheme.ord_mul ne zero]
  exact ⟨regular_order t, Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg⟩

variable (f : Y ⟶ X) [IsDominant f]
  (comm : algebraMap X.functionField Y.functionField = f.functionFieldMap.hom)
  (T : Frame X.functionField D)

include comm in
theorem Frame.linear (U : X.Opens) [Nonempty U] :
    ∃ b : Γ((pushforward f).obj D.sheaf, U) →ₗ[Γ(X, U)] X.functionField,
      ∀ s, b s = T.τ.symm (value D.sheafι (f ⁻¹ᵁ U) s) 1 := by
  refine ⟨{ toFun := fun s ↦ T.τ.symm (value D.sheafι (f ⁻¹ᵁ U) s) 1
            map_add' := fun s t ↦ ?_
            map_smul' := fun r s ↦ ?_ }, fun _ ↦ rfl⟩
  · erw [map_add (value D.sheafι _), map_add, LinearMap.add_apply]
  erw [pushforward_obj_smul, value_smul]
  have h : Y.germToFunctionField (f ⁻¹ᵁ U) (f.app U r) =
      algebraMap X.functionField Y.functionField (X.germToFunctionField U r) := by
    rw [comm]
    exact (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) r).symm
  erw [h, ← Algebra.smul_def (X.germToFunctionField U r), _root_.map_smul]
  rfl

include comm in
theorem Frame.counit [IsNormalScheme X] [IsNormalScheme Y] (sur : Function.Surjective f)
    {p : ℕ} (hp : 0 < p) (height : ∀ x, Frobenius.HeightOne p (f.stalkMap x).hom) :
    ∃ tr : (pushforward f).obj D.sheaf ⟶ unit X,
      ∀ (U : X.Opens) [Nonempty U] (s : Γ(D.sheaf, f ⁻¹ᵁ U)),
        X.germToFunctionField U (tr.app U s) = T.τ.symm (value D.sheafι (f ⁻¹ᵁ U) s) 1 := by
  choose b hb using fun (U : X.Opens) [Nonempty U] ↦ T.linear f comm U
  have reg (U : X.Opens) [Nonempty U] (s : Γ((pushforward f).obj D.sheaf, U)) :
      ∃ t, value (Scheme.toRationalFunctions X) U t = b U s := by
    let V := f ⁻¹ᵁ U
    have mem : ∀ t : CodimensionOnePoint Y, (t : Y) ∈ V →
        algebraMap X.functionField Y.functionField (b U s) ∈ localRing t := by
      intro t ht
      rw [hb]
      apply (T.test t _).mpr _ 1 (one_mem _)
      rw [LinearEquiv.apply_symm_apply]
      exact (divisor_value D V _).mp ⟨s, rfl⟩ t ht
    obtain ⟨a, ha⟩ := regular_value V _ mem
    erw [value_unit] at ha
    suffices ∃ r, X.germToFunctionField U r = b U s by
      obtain ⟨r, hr⟩ := this
      exact ⟨r, (value_unit _ _).trans hr⟩
    apply Scheme.exists_germToFunctionField_eq_of_forall_mem_range
    intro x hx
    obtain ⟨y, rfl⟩ := sur x
    let A := X.presheaf.stalk (f y)
    let B := Y.presheaf.stalk y
    let _ := (f.stalkMap y).hom.toAlgebra
    have : Algebra.IsIntegral A B := Frobenius.HeightOne.integral hp (height y)
    let _ := ((algebraMap B Y.functionField).comp (algebraMap A B)).toAlgebra
    have : IsScalarTower A B Y.functionField := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower A X.functionField Y.functionField := .of_algebraMap_eq fun z ↦ by
      rw [comm]
      exact (f.functionFieldMap_algebraMap_stalk y z).symm
    apply (integral_preimage (A := A) (B := B) (L := Y.functionField) _).mp
    exact ⟨Y.presheaf.germ V y hx a, (Y.algebraMap_germ_eq_germToFunctionField hx a).trans ha⟩
  have res {U V : X.Opens} [Nonempty U] [Nonempty V] (j : V ⟶ U)
      (s : Γ((pushforward f).obj D.sheaf, U)) :
      b V (((pushforward f).obj D.sheaf).presheaf.map j.op s) = b U s := by
    rw [hb, hb]
    exact congrArg (fun z ↦ T.τ.symm z 1) (value_res D.sheafι
      (homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx ↦ j.le hx)) s)
  obtain ⟨tr, ev⟩ := glue _ Scheme.toRationalFunctions_app_injective b res reg
  exact ⟨tr, fun U _ s ↦ (value_unit _ _).symm.trans ((ev U s).trans (hb U s))⟩

end Surfaces.Red.Canonical
