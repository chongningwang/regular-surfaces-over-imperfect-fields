/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Portions copyright (c) 2026 The Tau Ceti contributors.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FinitePairing
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward

/-! # Scheme base change for finite duality -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open Scheme.Modules Opposite
namespace Surfaces.Eff.FiniteDuality
universe u
variable {X Y : Scheme.{u}}

section Affine

variable {X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

-- Adapted from TauCeti's Modules.Quasicoherent.Pushforward.BaseChange.
-- Affineness of the inverse image allows arbitrary scalar extension on the chart.
theorem affineChange_bijective (H : IsPullback g' f' f g) [IsAffineHom f]
    (M : X.Modules) [M.IsQuasicoherent] {W : S.Opens}
    (hW : IsAffineOpen W) {W' : S'.Opens} (hW' : IsAffineOpen W') (h : W' ≤ g ⁻¹ᵁ W) :
    Function.Bijective (((pushforwardBaseChange H.toCommSq).app M).app W') := by
  -- Both sides are base changes of `Γ(f⁻¹ W, M) = Γ(W, f_* M)` from `Γ(S, W)` to `Γ(S', W')`,
  -- and the base change morphism is compatible with the two base-change maps. First the
  -- source, by base change of sections over the affine opens `W' ≤ g⁻¹ W`.
  let N := (pushforward f).obj M
  let : Algebra Γ(S, W) Γ(S', W') := (g.appLE W W' h).hom.toAlgebra
  let : Module Γ(S, W) Γ((pullback g).obj N, W') := Module.compHom _ (algebraMap Γ(S, W) Γ(S', W'))
  have : IsScalarTower Γ(S, W) Γ(S', W') Γ((pullback g).obj N, W') :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let α : Γ(N, W) →ₗ[Γ(S, W)] Γ((pullback g).obj N, W') :=
    { toFun := g.pullbackSectionsLE N W W' h
      map_add' := map_add _
      map_smul' := (g.pullbackSectionsLE N W W' h).map_smulₛₗ }
  have hα := g.isBaseChange_pullbackSectionsLE N hW hW' h (fun _ ↦ rfl) α fun _ ↦ rfl
  -- On the target, apply affine base change to sections over the preimage of W.
  have hUY := Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq H.w h
  let : Module Γ(S, W) Γ(M, f ⁻¹ᵁ W) := (inferInstance : Module Γ(S, W) Γ(N, W))
  let : Algebra Γ(S, W) Γ(X, f ⁻¹ᵁ W) := (f.appLE W (f ⁻¹ᵁ W) le_rfl).hom.toAlgebra
  have : IsScalarTower Γ(S, W) Γ(X, f ⁻¹ᵁ W) Γ(M, f ⁻¹ᵁ W) := .of_algebraMap_smul fun r m ↦ by
    rw [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE_eq_app]
    rfl
  let : Module Γ(S', W') Γ((pullback g').obj M, f' ⁻¹ᵁ W') :=
    (inferInstance : Module Γ(S', W') Γ((pushforward f').obj ((pullback g').obj M), W'))
  let : Algebra Γ(S', W') Γ(X', f' ⁻¹ᵁ W') := (f'.appLE W' (f' ⁻¹ᵁ W') le_rfl).hom.toAlgebra
  have : IsScalarTower Γ(S', W') Γ(X', f' ⁻¹ᵁ W') Γ((pullback g').obj M, f' ⁻¹ᵁ W') :=
    .of_algebraMap_smul fun r m ↦ by
      rw [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE_eq_app]
      rfl
  let : Module Γ(S, W) Γ((pullback g').obj M, f' ⁻¹ᵁ W') :=
    Module.compHom _ (algebraMap Γ(S, W) Γ(S', W'))
  have : IsScalarTower Γ(S, W) Γ(S', W') Γ((pullback g').obj M, f' ⁻¹ᵁ W') :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hβ := Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear g' M H hW hW' h
    le_rfl (hW.preimage f) hUY
  -- The base change map on sections over `W'` is linear over `Γ(S', W')` and compatible with
  -- the two pullbacks of sections.
  let φ : Γ((pullback g).obj N, W') →ₗ[Γ(S', W')]
      Γ((pushforward f').obj ((pullback g').obj M), W') :=
    { toFun := ((pushforwardBaseChange H.toCommSq).app M).app W'
      map_add' := map_add _
      map_smul' := Hom.app_smul _ }
  exact IsBaseChange.bijective_of_comp_eq hα hβ φ fun s ↦
    (pushforwardBaseChange_app_app_pullbackSectionsLE H.toCommSq M W W' h s).trans
      (Scheme.Hom.pullbackSectionsLEBaseLinear_apply g' M _ h _ _ _ s).symm


/-- Direct image under an affine morphism commutes with arbitrary base change. -/
theorem affineChange_iso (H : IsPullback g' f' f g) [IsAffineHom f]
    (M : X.Modules) [M.IsQuasicoherent] :
    IsIso ((pushforwardBaseChange H.toCommSq).app M) :=
  Hom.isIso_of_isBasis _ g.isBasis_range_affineOpens_le_preimage fun i ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (affineChange_bijective H M i.val.2.property i.val.1.property i.property)

end Affine

open MonoidalClosed

variable {X' Y' : Scheme.{u}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X} {p : Y' ⟶ Y}
  (H : IsPullback p f' f g) [IsAffineHom f] [IsAffineHom f'] {R : Y.Modules} {W : X.Modules}
  [R.IsQuasicoherent] [W.IsQuasicoherent]

omit [IsAffineHom f'] [W.IsQuasicoherent] in
theorem changed_comparison_iso (t : (pushforward f).obj R ⟶ W)
    (s : (pushforward f').obj ((pullback p).obj R) ⟶ (pullback g).obj W)
    (e : (pushforwardBaseChange H.toCommSq).app R ≫ s = (pullback g).map t)
    [IsIso (comparison f t)]
    [IsIso ((pullbackIhomComparison (algebraSheaf f) g).app W)] :
    IsIso (comparison f' s) := by
  have := affineChange_iso H R
  have : IsIso (algebraChange H.toCommSq) := by
    have := affineChange_iso H (𝟙_ Y.Modules)
    unfold algebraChange
    infer_instance
  have : IsIso (pre (algebraChange H.toCommSq)) := pre_isIso (asIso (algebraChange H.toCommSq))
  have h := comparison_change H.toCommSq t s e
  rw [← isIso_comp_right_iff _ ((pre (algebraChange H.toCommSq)).app ((pullback g).obj W)),
    ← isIso_comp_left_iff ((pushforwardBaseChange H.toCommSq).app R) _, h]
  infer_instance

omit [IsAffineHom f] in
theorem reflect_iso {M N : Y'.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (a : M ⟶ N) [ha : IsIso ((pushforward f').map a)] : IsIso a := by
  refine Hom.isIso_of_bijective_app a (fun i : X'.affineOpens ↦ i.property.preimage f')
    (f'.iSup_preimage_eq_top (iSup_affineOpens_eq_top X')) fun i ↦ ?_
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    (((Hom.isIso_iff_isIso_app (φ := (pushforward f').map a)).mp ha) i.val)

variable [QuasiSeparatedSpace Y'] (D' : Cover X')

omit [W.IsQuasicoherent] in
/-- A compatible trace determines the unique map to the dual after base change. -/
theorem change_exists (t : (pushforward f).obj R ⟶ W) :
    ∃! a : (pullback p).obj R ⟶ dual f' ((pullback g).obj W) D',
      (pushforwardBaseChange H.toCommSq).app R ≫ (pushforward f').map a ≫
        counit f' ((pullback g).obj W) D' = (pullback g).map t := by
  have := affineChange_iso H R
  have h := (Iso.homCongr (asIso ((pushforwardBaseChange H.toCommSq).app R)).symm
    (Iso.refl ((pullback g).obj W))).bijective.comp
      (bijective f' ((pullback g).obj W) D' ((pullback p).obj R))
  simpa only [Function.comp_def, Iso.homCongr_apply, Iso.symm_inv, asIso_hom,
    Iso.refl_hom, Category.comp_id] using h.existsUnique ((pullback g).map t)

variable [QuasiSeparatedSpace Y] (D : Cover X)
  [(algebraSheaf f).IsFinitePresentation] [(algebraSheaf f').IsFinitePresentation]

/-- The counit square characterizes the isomorphism whenever pullback commutes
with internal Hom from the finite algebra. -/
theorem baseChange_unique (W : X.Modules) [W.IsQuasicoherent]
    [IsIso ((pullbackIhomComparison (algebraSheaf f) g).app W)] :
    ∃! a : (pullback p).obj (dual f W D) ≅ dual f' ((pullback g).obj W) D',
      (pushforwardBaseChange H.toCommSq).app (dual f W D) ≫ (pushforward f').map a.hom ≫
        counit f' ((pullback g).obj W) D' = (pullback g).map (counit f W D) := by
  obtain ⟨a, ha, hu⟩ := change_exists H D' (counit f W D)
  let t := counit f' ((pullback g).obj W) D'
  have := comparison_iso f (counit f W D) (bijective f W D)
  have := comparison_iso f' t (bijective f' ((pullback g).obj W) D')
  have h := changed_comparison_iso H (counit f W D) ((pushforward f').map a ≫ t) ha
  have e := comparison_natural f' ((pushforward f').map a ≫ t) t a (𝟙 _) (Category.comp_id _).symm
  rw [(ihom (algebraSheaf f')).map_id, Category.comp_id] at e
  have : IsIso ((pushforward f').map a) := by
    rw [← isIso_comp_right_iff _ (comparison f' t), e]
    exact h
  have := reflect_iso (f' := f') a
  exact ⟨asIso a, ha, fun b hb ↦ Iso.ext (hu b.hom hb)⟩

omit [IsAffineHom f'] [QuasiSeparatedSpace Y'] [QuasiSeparatedSpace Y]
    [(algebraSheaf f').IsFinitePresentation] in
theorem change_condition (W : X.Modules) [W.IsQuasicoherent]
    (h : Flat g ∨ (algebraSheaf f).IsLocallyFree) :
    IsIso ((pullbackIhomComparison (algebraSheaf f) g).app W) := by
  rcases h with h | h
  · exact g.isIso_pullbackIhomComparison_app (algebraSheaf f) W
  · let E : FiniteLocallyFreeSheaf X := ⟨algebraSheaf f, h, inferInstance⟩
    have := FiniteLocallyFreeSheaf.isIso_pullbackIhomComparison E g
    exact (NatTrans.isIso_iff_isIso_app _).mp this W

/-- Flat base change, or arbitrary base change for finite locally free maps. -/
def baseChangeIso (W : X.Modules) [W.IsQuasicoherent]
    (h : Flat g ∨ (algebraSheaf f).IsLocallyFree) :
    (pullback p).obj (dual f W D) ≅ dual f' ((pullback g).obj W) D' :=
  have := change_condition (f := f) W h
  (baseChange_unique H D' D W).exists.choose

theorem baseChange_counit (W : X.Modules) [W.IsQuasicoherent]
    (h : Flat g ∨ (algebraSheaf f).IsLocallyFree) :
    (pushforwardBaseChange H.toCommSq).app (dual f W D) ≫
      (pushforward f').map (baseChangeIso H D' D W h).hom ≫ counit f' ((pullback g).obj W) D' =
        (pullback g).map (counit f W D) := by
  have := change_condition (f := f) W h
  exact (baseChange_unique H D' D W).exists.choose_spec

end Surfaces.Eff.FiniteDuality
