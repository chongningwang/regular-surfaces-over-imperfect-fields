/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlbaneseDimension
public import Surfaces.Red.Frobenius.Charts
public import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.Normalization.IsIso

/-! # Realizing height one as a factorization of absolute Frobenius

Extend the reverse map on function fields by the universal property of
normalization. No bound on the degree of the ground field over its powers
is needed.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {X Y S : Scheme.{u}}

/-- Extend a generic lift between schemes integral over the same base when
the source of the lift is normal. -/
theorem extend_generic [IsIntegral X] [IsNormalScheme X]
    (f : X ⟶ S) [IsIntegralHom f] (v : Y ⟶ S) [IsIntegralHom v]
    (j : Spec X.functionField ⟶ Y)
    (hj : X.fromSpecStalk (genericPoint X) ≫ f = j ≫ v) :
    ∃ g : X ⟶ Y, g ≫ v = f ∧ X.fromSpecStalk (genericPoint X) ≫ g = j := by
  let i := X.fromSpecStalk (genericPoint X)
  let a := i ≫ f
  let e := a.normalizationDesc i f rfl
  have : IsIso e := isIso_normalizationDesc_fromSpecStalk_genericPoint (fun _ ↦ inferInstance) f
  let b := a.normalizationDesc j v hj
  refine ⟨inv e ≫ b, ?_, ?_⟩
  · rw [Category.assoc, ← cancel_epi e, IsIso.hom_inv_id_assoc]
    exact (a.normalizationDesc_comp j v hj).trans (a.normalizationDesc_comp i f rfl).symm
  · have t : a.toNormalization ≫ e = i := a.toNormalization_normalizationDesc _ _ rfl
    change i ≫ inv e ≫ b = j
    refine (congrArg (· ≫ inv e ≫ b) t.symm).trans ?_
    rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact a.toNormalization_normalizationDesc _ _ hj

theorem height_generic [IsIntegral X] [IsIntegral Y] {p : ℕ} (f : Y ⟶ X)
    [IsDominant f] (h : ∀ y, Frobenius.HeightOne p (f.stalkMap y).hom) :
    Frobenius.HeightOne p f.functionFieldMap.hom := by
  intro z
  obtain ⟨w, hw⟩ := h (genericPoint Y) z
  refine ⟨algebraMap _ X.functionField w, ?_⟩
  rw [f.functionFieldMap_algebraMap_stalk]
  simpa only [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl,
    CommRingCat.hom_id, RingHom.id_apply] using hw

variable {p : ℕ} [Fact p.Prime]

theorem power_inverse [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] (h : Frobenius.HeightOne p f.functionFieldMap.hom)
    (hy : (p : Y.functionField) = 0) :
    ∃ ψ : Y.functionField ⟶ X.functionField,
      ψ ≫ f.functionFieldMap = CommRingCat.ofHom (TauCeti.powRingHom Y.functionField p hy) := by
  let r (y : Y.functionField) := (h y).choose
  let i := f.functionFieldMap.hom
  let F := TauCeti.powRingHom Y.functionField p hy
  have hi (y : Y.functionField) : i (r y) = F y :=
    (h y).choose_spec.trans (TauCeti.powRingHom_apply hy y).symm
  let ψ : Y.functionField →+* X.functionField :=
    { toFun := r
      map_zero' := i.injective (by rw [hi, map_zero, map_zero])
      map_one' := i.injective (by rw [hi, map_one, map_one])
      map_add' := fun a b ↦ i.injective (by rw [hi, map_add, map_add, hi, hi])
      map_mul' := fun a b ↦ i.injective (by rw [hi, map_mul, map_mul, hi, hi]) }
  exact ⟨CommRingCat.ofHom ψ, CommRingCat.hom_ext (RingHom.ext hi)⟩

theorem root_factor [IsIntegral X] [IsNormalScheme X] [IsIntegral Y]
    (f : Y ⟶ X) [IsIntegralHom f] [IsDominant f]
    (hx : (p : Γ(X, ⊤)) = 0) (h : Frobenius.HeightOne p f.functionFieldMap.hom) :
    ∃ g : X ⟶ Y, g ≫ f = X.frobenius p hx ∧
      f ≫ g = Y.frobenius p (Scheme.natCast_eq_zero_of_hom f hx) ∧
      IsUniversalHomeomorphism g ∧ IsUniversalHomeomorphism f := by
  let i := X.fromSpecStalk (genericPoint X)
  let j := Y.fromSpecStalk (genericPoint Y)
  let hy := Scheme.natCast_eq_zero_of_hom f hx
  have hK : (p : X.functionField) = 0 := by
    simpa only [map_natCast, map_zero] using congr((X.germToFunctionField ⊤) $hx)
  have hL : (p : Y.functionField) = 0 := by
    simpa only [map_natCast, map_zero] using congr((Y.germToFunctionField ⊤) $hy)
  obtain ⟨ψ, hψ⟩ := power_inverse f h hL
  have eq : f.functionFieldMap ≫ ψ =
      CommRingCat.ofHom (TauCeti.powRingHom X.functionField p hK) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply f.functionFieldMap.hom.injective
    rw [CommRingCat.hom_ofHom, TauCeti.powRingHom_apply, map_pow]
    exact (congrArg (fun l : Y.functionField ⟶ Y.functionField ↦ l.hom (f.functionFieldMap a))
      hψ).trans (TauCeti.powRingHom_apply _ _)
  have lift : i ≫ X.frobenius p hx = (Spec.map ψ ≫ j) ≫ f := by
    dsimp only [i, j]
    rw [Category.assoc, ← f.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc,
      eq, Scheme.Spec_map_powRingHom, Scheme.frobenius_naturality]
  obtain ⟨g, gf, ig⟩ := extend_generic _ _ _ lift
  have fg : f ≫ g = Y.frobenius p hy := by
    refine ext_of_isDominant_of_isSeparated f ?_ j ?_
    · rw [Category.assoc, gf, Scheme.frobenius_naturality]
    · dsimp only [j] at ig ⊢
      rw [← Category.assoc, ← f.SpecMap_functionFieldMap_fromSpecStalk, Category.assoc, ig,
        ← Spec.map_comp_assoc, hψ, Scheme.Spec_map_powRingHom, Scheme.frobenius_naturality]
  exact ⟨g, gf, fg, Scheme.isUniversalHomeomorphism_of_comp_eq_iterateFrobenius f hy 1
    (by rw [Scheme.iterateFrobenius_one, gf]) (by rw [Scheme.iterateFrobenius_one, fg]),
    Scheme.isUniversalHomeomorphism_of_comp_eq_iterateFrobenius g hx 1
      (by rw [Scheme.iterateFrobenius_one, fg]) (by rw [Scheme.iterateFrobenius_one, gf])⟩

end Surfaces.Eff
