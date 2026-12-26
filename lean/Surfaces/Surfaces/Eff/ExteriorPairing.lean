/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Red.Duality.Trace
public import Surfaces.Eff.TraceTensor

/-! # The trace pairing on sections of the line of homomorphisms -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory Trace

namespace Surfaces.Eff.ProductTrace

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} (L K : InvertibleSheaf X)

/-- The line representing homomorphisms from L to K. -/
abbrev homLine := L.dual.tensorProduct K

def evaluate : L.obj ⊗ (homLine L K).obj ≅ K.obj :=
  whiskerLeftIso L.obj (InvertibleSheaf.tensorProductObjIso L.dual K) ≪≫
    (α_ L.obj L.dual.obj K.obj).symm ≪≫
    whiskerRightIso L.evaluationDualIso K.obj ≪≫ λ_ K.obj

def sectionMap (s : Γ((homLine L K).obj, ⊤)) : L.obj ⟶ K.obj :=
  multiply L (homLine L K) s ≫ (evaluate L K).hom

theorem sectionMap_app (s : Γ((homLine L K).obj, ⊤)) (U : X.Opens) (x : Γ(L.obj, U)) :
    (sectionMap L K s).app U x = (evaluate L K).hom.app U
      (tmulRight L.obj ((homLine L K).obj.presheaf.map U.leTop.op s) x) := by
  rw [sectionMap, Hom.comp_app, ConcreteCategory.comp_apply, multiply_app]

theorem sectionMap_bijective : Function.Bijective (sectionMap L K) :=
  (Iso.homCongr (Iso.refl L.obj) (evaluate L K)).bijective.comp
    (multiply_bijective L (homLine L K))

variable [X.Over (Spec (.of k))] {n : ℕ}

def pairing (tr : Module.Dual k (Cohomology K.obj n)) :
    Γ((homLine L K).obj, ⊤) →ₗ[k] Module.Dual k (Cohomology L.obj n) where
  toFun s := tr.comp (cohomologyMapBaseLinear k X (sectionMap L K s) n)
  map_add' s t := by
    rw [sectionMap, multiply_add, Preadditive.add_comp, cohomologyMapBaseLinear_add,
      LinearMap.comp_add]
    rfl
  map_smul' r s := by
    unfold sectionMap
    rw [base_smul_globalSections, multiply_smul, Category.assoc, cohomologyMapBaseLinear_comp]
    ext z
    simp only [LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply]
    rw [← LinearMap.map_smul, ← LinearMap.map_smul, base_smul_cohomology, cohomology_smul]
    simp only [cohomologyMapBaseLinear_apply]

theorem perfect_iff (tr : Module.Dual k (Cohomology K.obj n)) :
    Function.Bijective (pairing L K tr) ↔
    Function.Bijective (fun b : L.obj ⟶ K.obj ↦ tr.comp (cohomologyMapBaseLinear k X b n)) :=
  Function.Bijective.of_comp_iff
    (fun b : L.obj ⟶ K.obj ↦ tr.comp (cohomologyMapBaseLinear k X b n))
    (sectionMap_bijective L K)

theorem pairing_apply (tr : Module.Dual k (Cohomology K.obj n))
    (s : Γ((homLine L K).obj, ⊤)) (x : Cohomology L.obj n) :
    pairing L K tr s x = tr (cohomologyMapBaseLinear k X (sectionMap L K s) n x) := by rfl

end Surfaces.Eff.ProductTrace
