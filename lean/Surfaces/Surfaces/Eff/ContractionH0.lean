/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Frames
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction

/-! # Line bundles under contractions

The adjunction unit for any line bundle is an isomorphism by pulling back
local frames and comparing their coefficients. In particular every section
of a pullback comes from the base.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

variable {X B : Scheme.{u}} (g : X ⟶ B) [IsContraction g]

theorem contraction_unit (L : InvertibleSheaf B) :
    IsIso ((pullbackPushforwardAdjunction g).unit.app L.obj) := by
  refine isIso_of_forall_exists_bijective_smul (L := L.obj) _ ?_
  intro x
  obtain ⟨V, hx, aff, s, gen⟩ := affine_frame L x
  refine ⟨V, hx, s, fun W i ↦ ?_⟩
  have a := gen.pull aff g
  let j : g ⁻¹ᵁ W ⟶ g ⁻¹ᵁ V := homOfLE (g.preimage_mono i.le)
  have b := (le_nonvanishingLocus_iff _ (𝟙 _)).mp a _ j
  rw [Category.comp_id, Scheme.Hom.pullbackSections_apply] at b
  exact b.comp (ConcreteCategory.bijective_of_isIso (g.app W))

theorem contraction_pull_injective : Function.Injective (LineBundleClass.pullback g) := by
  intro M N eq
  obtain ⟨L, rfl⟩ := mk_surjective M
  obtain ⟨P, rfl⟩ := mk_surjective N
  rw [pullback_mk, pullback_mk, mk_eq_mk_iff] at eq
  obtain ⟨e⟩ := eq
  have := contraction_unit g L
  have := contraction_unit g P
  let u := (pullbackPushforwardAdjunction g).unit
  exact mk_eq_mk_iff.mpr ⟨asIso (u.app L.obj) ≪≫ (pushforward g).mapIso e ≪≫
    (asIso (u.app P.obj)).symm⟩

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [B.Over (Spec (.of k))]

theorem contraction_h0 (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))
    (L : InvertibleSheaf B) :
    Module.finrank k (Cohomology ((InvertibleSheaf.pullback g).obj L).obj 0) =
      Module.finrank k (Cohomology L.obj 0) := by
  have : g.IsOver (Spec (.of k)) := ⟨base⟩
  have := contraction_unit g L
  let e : L.obj ≅ (pushforward g).obj ((Scheme.Modules.pullback g).obj L.obj) :=
    asIso ((pullbackPushforwardAdjunction g).unit.app L.obj)
  rw [finrank_cohomology_congr k e,
    finrank_cohomology_zero_eq_finrank_globalSections,
    finrank_cohomology_zero_eq_finrank_globalSections]
  let N := (Scheme.Modules.pullback g).obj L.obj
  let u : Γ((pushforward g).obj N, ⊤) ≃ₗ[k] Γ(N, ⊤) :=
    { toFun := id
      invFun := id
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' r s := by
        change g.appTop (baseRingToGlobalSections k B r) • (show Γ(N, ⊤) from s) =
          baseRingToGlobalSections k X r • (show Γ(N, ⊤) from s)
        rw [baseRingToGlobalSections_apply, ← CommRingCat.comp_apply,
          ← Scheme.Hom.comp_appTop, base, ← baseRingToGlobalSections_apply] }
  exact u.finrank_eq.symm

end Surfaces.Eff
