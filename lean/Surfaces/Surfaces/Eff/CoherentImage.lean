/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AffineCohomology
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-! # Coherence of direct images from regular projective surfaces -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

/-- Over an affine base it suffices to check finiteness in degree zero. -/
theorem coherent_affine_image (R : CommRingCat.{u}) [IsNoetherianRing R]
    (Z : Scheme.{u}) [Z.Over (Spec R)] [IsProper (Z ↘ Spec R)]
    (L : Z.Modules) [L.IsFinitePresentation] [Module.Finite R (Cohomology L 0)] :
    ((pushforward (Z ↘ Spec R)).obj L).IsFinitePresentation := by
  let N := (pushforward (Z ↘ Spec R)).obj L
  have : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward L _
  let V := moduleSpecΓFunctor.obj N
  let e : Γ(L, ⊤) ≃ₗ[R] V :=
    { AddEquiv.refl _ with
      map_smul' := fun r x ↦ by
        rw [base_smul_globalSections, baseRingToGlobalSections_apply]
        rfl }
  have : Module.Finite R V := Module.Finite.equiv ((cohomologyZeroBaseLinearEquiv R Z L).trans e)
  have : Module.FinitePresentation R V := Module.finitePresentation_of_finite _ _
  exact (SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_of_iso
    (@asIso _ _ _ _ N.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent N))
    (isFinitePresentation_tilde V)

/-- Compute the direct image on affine opens by flat base change. -/
theorem coherent_surface_image_of_projection {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [IsNoetherian Y]
    [IsProper (Y ↘ Spec (.of k))] {J : Type u} [Finite J]
    (proj : X ⟶ Coordinates.space k J) [proj.IsOver (Spec (.of k))] [IsFinite proj]
    (f : X ⟶ Y) [IsProper f]
    (base : f ≫ Y ↘ Spec (.of k) = X ↘ Spec (.of k))
    (M : X.Modules) [M.IsFinitePresentation] :
    ((pushforward f).obj M).IsFinitePresentation := by
  refine isFinitePresentation_of_isFinitePresentation_restrict _
    (fun U : Y.affineOpens ↦ U.val) (iSup_affineOpens_eq_top Y) fun U ↦ ?_
  apply (isFinitePresentation_restrict_iff_of_isIso _ U.property.isoSpec.inv).mp
  let R := Γ(Y, U.val)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  let j := U.property.fromSpec
  have : IsOpenImmersion j := U.property.isOpenImmersion_fromSpec
  obtain ⟨φ, eq⟩ := Spec.map_surjective (j ≫ Y ↘ Spec (.of k))
  algebraize [φ.hom]
  let Z := Limits.pullback f j
  let i := Limits.pullback.fst f j
  let _ : Z.Over (Spec R) := ⟨Limits.pullback.snd f j⟩
  have sq : IsPullback i (Z ↘ Spec R) f j := IsPullback.of_hasPullback _ _
  have : IsProper (Z ↘ Spec R) := MorphismProperty.of_isPullback sq inferInstance
  have : IsAffineHom j := IsAffineHom.of_comp j (Y ↘ Spec (.of k))
  have : IsAffineHom i := MorphismProperty.of_isPullback sq.flip inferInstance
  have w : i ≫ X ↘ Spec (.of k) = (Z ↘ Spec R) ≫ Spec.algebraMap k R := by
    rw [← base, ← Category.assoc, sq.w, Category.assoc, ← eq]
    rfl
  have fin := finite_over_affine_of_projection proj i w ((pullback i).obj M) 0
  have := isIso_pushforwardBaseChange_app sq M
  let e := (restrictFunctorComp U.property.isoSpec.inv U.val.ι).app ((pushforward f).obj M)
  exact (SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_of_iso
    (e.symm ≪≫ (restrictFunctorIsoPullback j).app _ ≪≫
      asIso ((pushforwardBaseChange sq.toCommSq).app M)).symm
    (coherent_affine_image R Z ((pullback i).obj M))

/-- Compute the direct image on affine opens by flat base change. -/
theorem coherent_surface_image {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [IsNoetherian Y]
    [IsProper (Y ↘ Spec (.of k))] (h : RegularSurface k X) (f : X ⟶ Y) [IsProper f]
    (base : f ≫ Y ↘ Spec (.of k) = X ↘ Spec (.of k))
    (M : X.Modules) [M.IsFinitePresentation] :
    ((pushforward f).obj M).IsFinitePresentation := by
  obtain ⟨J, fin, proj, over, hf⟩ := Coordinates.finite_map h
  exact coherent_surface_image_of_projection proj f base M

end Surfaces.Eff
