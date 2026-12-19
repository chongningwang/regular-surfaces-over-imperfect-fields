/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SmoothSection
public import Surfaces.Eff.TorsionQuotient
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-! # Direct image of the structure sheaf on a trivialized family

We compare this sheaf both with the finite direct image in a Stein
factorization and with a free sheaf after flat base change.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

variable {k : Type u} [Field k] {X B E W C : Scheme.{u}}

/-- Functions on a proper scheme, viewed as a free module sheaf on the point. -/
theorem free_over_point [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    [Module.Finite k (Cohomology (unit C) 0)] :
    let c := C ↘ Spec (.of k)
    ∃ (I : Type u) (_ : Fintype I),
      Nonempty ((pushforward c).obj (unit C) ≅ SheafOfModules.free I) := by
  intro c
  let M := (pushforward c).obj (unit C)
  let V := (moduleSpecΓFunctor (R := .of k)).obj M
  let e : Γ(unit C, ⊤) ≃ₗ[k] V :=
    { AddEquiv.refl _ with
      map_smul' := fun r x ↦ by
        rw [base_smul_globalSections, baseRingToGlobalSections_apply]
        rfl }
  have fin : Module.Finite k V :=
    Module.Finite.equiv ((cohomologyZeroBaseLinearEquiv k C (unit C)).trans e)
  let b := Module.Free.chooseBasis k V
  let I := Module.Free.ChooseBasisIndex k V
  refine ⟨I, Fintype.ofFinite _, ⟨(asIso M.fromTildeΓ).symm ≪≫ ?_⟩⟩
  exact (tilde.functor (.of k)).mapIso b.repr.toModuleIso ≪≫ tildeFinsupp I

/-- A contraction does not change the direct image of functions. -/
theorem contraction_pushforward (f : X ⟶ B) [IsContraction f] (g : B ⟶ E) :
    Nonempty ((pushforward (f ≫ g)).obj (unit X) ≅ (pushforward g).obj (unit B)) := by
  let r : unit B ⟶ (pushforward f).obj (unit X) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have : IsIso r := by
    apply Hom.isIso_of_isBasis r (B := fun U : B.affineOpens ↦ U.val)
      (by simpa using B.isBasis_affineOpens)
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (ConcreteCategory.bijective_of_isIso (f.app U.val))
  exact ⟨((pushforwardComp f g).app _).symm ≪≫ (pushforward g).mapIso (asIso r).symm⟩

/-- Flat change of base for the direct image of functions. -/
theorem change_structure {Y : Scheme.{u}} {a : X ⟶ E} {v : B ⟶ E} {q : Y ⟶ X} {b : Y ⟶ B}
    (s : IsPullback q b a v) [IsProper a] [Flat v] :
    Nonempty ((Scheme.Modules.pullback v).obj ((pushforward a).obj (unit X)) ≅
      (pushforward b).obj (unit Y)) := by
  have := isIso_pushforwardBaseChange_app s (unit X)
  exact ⟨asIso ((pushforwardBaseChange s.toCommSq).app (unit X)) ≪≫
    (pushforward b).mapIso (pullbackObjUnitIso q)⟩

/-- Two Cartesian squares, with common projection to the changed base,
identify the pullback of the direct image as a trivial vector bundle. -/
theorem change_to_product {a : X ⟶ E} {v : B ⟶ E} {q : W ⟶ X} {b : W ⟶ B}
    [C.Over (Spec (.of k))] {r : W ⟶ C} {π : B ⟶ Spec (.of k)}
    (s : IsPullback q b a v) (t : IsPullback r b (C ↘ Spec (.of k)) π)
    [IsProper a] [Flat v] [IsProper (C ↘ Spec (.of k))]
    [Module.Finite k (Cohomology (unit C) 0)] :
    ∃ (I : Type u) (_ : Fintype I),
      Nonempty ((Scheme.Modules.pullback v).obj ((pushforward a).obj (unit X)) ≅
        SheafOfModules.free I) := by
  obtain ⟨I, fin, ⟨e⟩⟩ := free_over_point (k := k) (C := C)
  obtain ⟨d⟩ := change_structure s
  obtain ⟨u⟩ := change_structure t
  exact ⟨I, fin, ⟨d ≪≫ u.symm ≪≫ (Scheme.Modules.pullback π).mapIso e ≪≫
    SheafOfModules.pullbackObjFreeIso π.toRingCatSheafHom I⟩⟩

end Surfaces.Eff
