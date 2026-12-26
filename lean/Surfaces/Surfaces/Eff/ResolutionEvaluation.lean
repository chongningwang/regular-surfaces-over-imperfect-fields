/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ResolutionExcision
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Quasicoherent

/-! # Evaluation on the open where a resolution is an isomorphism -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules Functor.LaxMonoidal

namespace Surfaces.Eff.ResolutionApproximation

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Over the common open, every open upstairs is the inverse image of an open downstairs. -/
theorem preimage_open [IsProper f] (W : X.Opens) (le : W ≤ f ⁻¹ᵁ f.isoLocus) :
    ∃ V ≤ f.isoLocus, f ⁻¹ᵁ V = W := by
  let T : Y.Opens := ⟨(f '' (W : Set X)ᶜ)ᶜ, (f.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨f.isoLocus ⊓ T, inf_le_left, le_antisymm ?_ ?_⟩
  · intro x hx
    by_contra out
    exact hx.2 ⟨x, out, rfl⟩
  intro x hx
  refine ⟨le hx, ?_⟩
  rintro ⟨y, out, eq⟩
  have hy : y ∈ f ⁻¹ᵁ f.isoLocus := show f y ∈ f.isoLocus from eq.symm ▸ le hx
  have h : (⟨y, hy⟩ : f ⁻¹ᵁ f.isoLocus) = ⟨x, le hx⟩ := by
    apply (f ∣_ f.isoLocus).homeomorph.injective
    apply Subtype.ext
    exact (morphismRestrict_base_coe f f.isoLocus ⟨y, hy⟩).trans
      (eq.trans (morphismRestrict_base_coe f f.isoLocus ⟨x, le hx⟩).symm)
  have eqyx : y = x := congrArg Subtype.val h
  exact out (eqyx.symm ▸ hx)

theorem counit [IsProper f] (M : X.Modules) :
    IsIso ((restrictFunctor (f ⁻¹ᵁ f.isoLocus).ι).map
      ((pullbackPushforwardAdjunction f).counit.app M)) := by
  apply isIso_restrictFunctor_map_of_isIso_app
  intro W hw
  obtain ⟨V, hv, rfl⟩ := preimage_open f W hw
  have := f.le_isoLocus_iff.mp hv
  let adj := pullbackPushforwardAdjunction f
  let N := (pushforward f).obj M
  have hi : IsIso ((adj.unit.app ((pushforward f).obj M)).app V) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have eq := Modification.bijective_sections f N V
    simpa only [Function.Bijective, Function.Injective, Function.Surjective,
      Scheme.Hom.pullbackSections_apply] using! eq
  have h := congr(Hom.app $(adj.right_triangle_components M) V)
  erw [Hom.comp_app, Hom.id_app, pushforward_map_app] at h
  exact @isIso_of_hom_comp_eq_id _ _ _ _ _ hi _ h

theorem app_bijective {M N : X.Modules} (e : M ⟶ N) {U : X.Opens}
    (iso : IsIso ((restrictFunctor U.ι).map e)) (V : X.Opens) (le : V ≤ U) :
    Function.Bijective (e.app V) := by
  let adj := restrictAdjunction U.ι
  have := isIso_restrictAdjunction_unit_app_app U.ι M (V := V) (by simpa using le)
  have := isIso_restrictAdjunction_unit_app_app U.ι N (V := V) (by simpa using le)
  have h := congr(Hom.app $(adj.unit.naturality e) V)
  change e.app V ≫ ((restrictAdjunction U.ι).unit.app N).app V =
    ((restrictAdjunction U.ι).unit.app M).app V ≫
      ((pushforward U.ι).map ((restrictFunctor U.ι).map e)).app V at h
  apply (ConcreteCategory.isIso_iff_bijective _).mp
  exact IsIso.of_isIso_fac_right h

variable (G : X.Modules) (L : InvertibleSheaf X)

/-- The positive twist and the direct image of the inverse twist cancel
over the open on which the resolution is an isomorphism. -/
theorem evaluation [IsProper f] :
    ∃ e : (G ⊗ L.obj) ⊗ (pullback f).obj ((pushforward f).obj L.dual.obj) ⟶ G,
      ∀ V ≤ f ⁻¹ᵁ f.isoLocus, Function.Bijective (e.app V) := by
  let P := G ⊗ L.obj
  let a := (pullbackPushforwardAdjunction f).counit.app L.dual.obj
  let d : P ⊗ L.dual.obj ≅ G :=
    α_ G L.obj L.dual.obj ≪≫ whiskerLeftIso G L.evaluationDualIso ≪≫ ρ_ G
  let F := restrictFunctor (f ⁻¹ᵁ f.isoLocus).ι
  have : IsIso (F.map a) := counit f L.dual.obj
  have : IsIso (F.map (P ◁ a)) := IsIso.of_isIso_fac_left (μ_natural_right F P a).symm
  refine ⟨(P ◁ a) ≫ d.hom, app_bijective _ (U := f ⁻¹ᵁ f.isoLocus) ?_⟩
  rw [Functor.map_comp]
  infer_instance

end Surfaces.Eff.ResolutionApproximation
