/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Glue
public import Surfaces.Eff.FiberProjection
public import Mathlib.RingTheory.Trace.Basic

/-! # Trace to a normal base

Integrality of the generic trace on affine opens gives the trace of regular
functions. For a double cover the composite with the unit is multiplication
by two, so cohomology of the structure sheaf descends away from two.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules Canonical Opposite

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
  [IsDominant f] [IsFinite f] [IsNormalScheme X]

theorem degree_trace (pos : 0 < horizontalDegree f) :
    let _ := f.functionFieldMap.hom.toAlgebra
    ∃ b : (pushforward f).obj (unit Y) ⟶ unit X,
      ∀ (U : X.Opens) [Nonempty U] (a : Γ(Y, f ⁻¹ᵁ U)),
        X.germToFunctionField U (b.app U a) =
          Algebra.trace X.functionField Y.functionField (Y.germToFunctionField (f ⁻¹ᵁ U) a) := by
  intro alg
  have deg : Module.finrank X.functionField Y.functionField = horizontalDegree f := by
    rw [horizontal_eq]
    exact Algebra.finrank_eq_of_equiv_equiv f.functionFieldMap.hom.rangeRestrictFieldEquiv
      (RingEquiv.refl _) rfl
  have := Module.finite_of_finrank_pos (deg.symm ▸ pos :
    0 < Module.finrank X.functionField Y.functionField)
  let M := (pushforward f).obj (unit Y)
  let tr := Algebra.trace X.functionField Y.functionField
  let v (U : X.Opens) [Nonempty U] : Γ(M, U) →ₗ[Γ(X, U)] X.functionField :=
    { toFun := fun a ↦ tr (value (Scheme.toRationalFunctions Y) (f ⁻¹ᵁ U) a)
      map_add' := fun a b ↦ by erw [map_add (value _ _), map_add]
      map_smul' := fun r a ↦ by
        erw [pushforward_obj_smul, value_smul]
        have e : Y.germToFunctionField (f ⁻¹ᵁ U) (f.app U r) =
            algebraMap X.functionField Y.functionField (X.germToFunctionField U r) :=
          (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) r).symm
        erw [e, ← Algebra.smul_def (X.germToFunctionField U r), _root_.map_smul]
        rfl }
  have res {U V : X.Opens} [Nonempty U] [Nonempty V] (j : V ⟶ U) (s : Γ(M, U)) :
      v V (M.presheaf.map j.op s) = v U s :=
    congrArg tr (value_res (Scheme.toRationalFunctions Y)
      (homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx ↦ j.le hx)) s)
  have ev (U : X.Opens) [Nonempty U] (s : Γ(Y, f ⁻¹ᵁ U)) :
      v U s = tr (Y.germToFunctionField (f ⁻¹ᵁ U) s) := congrArg tr (value_unit _ _)
  have reg (U : X.Opens) [Nonempty U] (s : Γ(M, U)) :
      ∃ t, value (Scheme.toRationalFunctions X) U t = v U s := by
    suffices ∃ t, X.germToFunctionField U t = v U s by
      obtain ⟨t, e⟩ := this
      exact ⟨t, (value_unit _ _).trans e⟩
    apply Scheme.exists_germToFunctionField_eq_of_forall_mem_range
    intro x hx
    obtain ⟨_, ⟨V, aff, rfl⟩, hv, sub⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    have : Nonempty V := ⟨⟨x, hv⟩⟩
    let j : V ⟶ U := homOfLE sub
    erw [← res j s, ev]
    let _ := ((algebraMap X.functionField Y.functionField).comp
      (algebraMap Γ(X, V) X.functionField)).toAlgebra
    have : IsScalarTower Γ(X, V) X.functionField Y.functionField :=
      .of_algebraMap_eq fun _ ↦ rfl
    have := functionField_isFractionRing_of_isAffineOpen X V aff
    have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen aff
    obtain ⟨b, e⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_trace (L := X.functionField)
        (Transfer.integral f aff (M.presheaf.map j.op s)))
    exact ⟨X.presheaf.germ V x hv b, (X.algebraMap_germ_eq_germToFunctionField hv b).trans e⟩
  obtain ⟨b, e⟩ := glue _ Scheme.toRationalFunctions_app_injective v res reg
  exact ⟨b, fun U _ s ↦ (value_unit _ _).symm.trans ((e U s).trans (ev U s))⟩


theorem trace_composite (pos : 0 < horizontalDegree f) :
    ∃ a : unit X ⟶ (pushforward f).obj (unit Y),
    ∃ b : (pushforward f).obj (unit Y) ⟶ unit X,
      a ≫ b = horizontalDegree f • 𝟙 (unit X) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have deg : Module.finrank X.functionField Y.functionField = horizontalDegree f := by
    rw [horizontal_eq]
    exact Algebra.finrank_eq_of_equiv_equiv f.functionFieldMap.hom.rangeRestrictFieldEquiv
      (RingEquiv.refl _) rfl
  obtain ⟨b, e⟩ := degree_trace f pos
  let a : unit X ⟶ (pushforward f).obj (unit Y) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  refine ⟨a, b, ext_nonempty ?_⟩
  intro U ne s
  have scale (n : ℕ) : Hom.app (n • 𝟙 (unit X)) U s = n • s := by
    induction n with
    | zero => rw [zero_smul, zero_smul, Hom.zero_app]; rfl
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul, Hom.add_app]
      exact congrArg (· + s) ih
  rw [scale, Hom.comp_app]
  apply X.germToFunctionField_injective U
  change X.germToFunctionField U (b.app U (f.app U s)) =
    X.germToFunctionField U (horizontalDegree f • (show Γ(X, U) from s))
  have eq : Y.germToFunctionField (f ⁻¹ᵁ U) (f.app U s) =
      algebraMap X.functionField Y.functionField (X.germToFunctionField U s) :=
    (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) s).symm
  erw [e, eq, Algebra.trace_algebraMap, deg, map_nsmul (X.germToFunctionField U).hom]

theorem cohomology_descent (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] (base : f ≫ X ↘ Spec (.of k) = Y ↘ Spec (.of k))
    (nz : (horizontalDegree f : k) ≠ 0) {i : ℕ}
    (zero : Subsingleton (Cohomology (unit Y) i)) :
    Subsingleton (Cohomology (unit X) i) := by
  have : f.IsOver (Spec (.of k)) := ⟨base⟩
  have pos : 0 < horizontalDegree f :=
    Nat.pos_of_ne_zero fun z ↦ nz (by rw [z, Nat.cast_zero])
  obtain ⟨a, b, e⟩ := trace_composite f pos
  have sub := (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom
    k (unit Y) i).injective.subsingleton
  let l := cohomologyMapBaseLinear k X a i
  apply Function.Injective.subsingleton (f := l)
  intro x y d
  have eq := congrArg (cohomologyMapBaseLinear k X b i) d
  let t : (unit X ⟶ unit X) →+ Module.End k (Cohomology (unit X) i) :=
    ⟨⟨fun c ↦ cohomologyMapBaseLinear k X c i, cohomologyMapBaseLinear_zero k X _ _ i⟩,
      fun _ _ ↦ cohomologyMapBaseLinear_add k X _ _ i⟩
  have sm : cohomologyMapBaseLinear k X (horizontalDegree f • 𝟙 (unit X)) i =
      horizontalDegree f • cohomologyMapBaseLinear k X (𝟙 (unit X)) i :=
    map_nsmul t _ _
  unfold l at eq
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp, e, sm,
    cohomologyMapBaseLinear_id, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.id_apply, ← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k] at eq
  exact smul_right_injective _ nz eq

end Surfaces.Eff
