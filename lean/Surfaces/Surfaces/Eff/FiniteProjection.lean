/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteDualityAdjunction
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Closed
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-! # The affine projection formula and the pushforward of the finite dual -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open Scheme.Modules Opposite
namespace Surfaces.Eff.FiniteDuality
universe u
variable {X Y : Scheme.{u}}

variable (f : Y ⟶ X) (Q : X.Modules)

abbrev algebraSheaf := (pushforward f).obj (𝟙_ Y.Modules)

/-- The projection map for the structure sheaf. -/
def projection : algebraSheaf f ⊗ Q ⟶ (pushforward f).obj ((pullback f).obj Q) :=
  (𝟙 (algebraSheaf f) ⊗ₘ (pullbackPushforwardAdjunction f).unit.app Q) ≫
    μ (pushforward f) _ _ ≫ (pushforward f).map (λ_ _).hom

theorem projection_tmul (U : X.Opens) (b : Γ(Y, f ⁻¹ᵁ U)) (x : Γ(Q, U)) :
    (projection f Q).app U (μ (sectionsFunctor U) (algebraSheaf f) Q
      (b ⊗ₜ[Γ(X, U)] x)) = b • f.pullbackSections Q U x := by
  have hn := congr($(μ_natural (sectionsFunctor U) (𝟙 (algebraSheaf f))
    ((pullbackPushforwardAdjunction f).unit.app Q)) (b ⊗ₜ[Γ(X, U)] x))
  have hp := SheafOfModules.pushforward_μ_app_tmul.{u} f.toRingCatSheafHom
    (𝟙_ Y.Modules) ((pullback f).obj Q) (op U) b (f.pullbackSections Q U x)
  rw [Scheme.Hom.pullbackSections_apply] at hp ⊢
  have hl := leftUnitor_hom_app_tmulRight (L := (pullback f).obj Q) b
    (((pullbackPushforwardAdjunction f).unit.app Q).app U x)
  erw [tmulRight_apply] at hl
  exact (congrArg ((λ_ ((pullback f).obj Q)).hom.app (f ⁻¹ᵁ U))
    ((congrArg ((μ (pushforward f) (𝟙_ Y.Modules) ((pullback f).obj Q)).app U)
      hn.symm).trans hp)).trans hl

theorem projection_natural {P Q : X.Modules} (a : P ⟶ Q) :
    (algebraSheaf f ◁ a) ≫ projection f Q =
      projection f P ≫ (pushforward f).map ((pullback f).map a) := by
  have e := (pullbackPushforwardAdjunction f).unit.naturality a
  simp only [Functor.id_map, Functor.comp_map] at e
  simp only [projection, id_tensorHom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, e, whiskerLeft_comp, Category.assoc]
  unfold algebraSheaf
  rw [μ_natural_right_assoc, ← Functor.map_comp, leftUnitor_naturality, Functor.map_comp]

variable [IsAffineHom f]

theorem projection_bijective [Q.IsQuasicoherent] {U : X.Opens} (h : IsAffineOpen U) :
    Function.Bijective ((projection f Q).app U) := by
  let := (f.app U).hom.toAlgebra
  let e := f.pullbackSectionsEquiv Q h (h.preimage f)
  have b := bijective_μ_sectionsFunctor (algebraSheaf f) Q h
  apply (Function.Bijective.of_comp_iff _ b).mp
  let g := ((sectionsFunctor U).map (projection f Q)).hom.comp
    (μ (sectionsFunctor U) (algebraSheaf f) Q).hom
  suffices ⇑g = ⇑e by
    change Function.Bijective ⇑g
    rw [this]
    exact e.bijective
  funext z
  change Γ(Y, f ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(Q, U) at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    erw [g.map_add, e.map_add, hx, hy]
    rfl
  | tmul b x =>
    have hb : e (b ⊗ₜ[Γ(X, U)] x) = b • f.pullbackSections Q U x := by
      erw [← f.pullbackSectionsEquiv_one_tmul Q h (h.preimage f), ← e.map_smul]
      congr 1
      symm
      exact (TensorProduct.smul_tmul' (R := Γ(X, U)) b (1 : Γ(Y, f ⁻¹ᵁ U)) x).trans
        (by rw [smul_eq_mul, mul_one]; rfl)
    exact (projection_tmul f Q U b x).trans hb.symm

instance [Q.IsQuasicoherent] : IsIso (projection f Q) :=
  Hom.isIso_of_bijective_app _ (fun i : X.affineOpens ↦ i.property) (iSup_affineOpens_eq_top X)
    (fun i ↦ projection_bijective f Q i.property)

variable {R S : Y.Modules} {W Z : X.Modules}

def Represents (t : (pushforward f).obj R ⟶ W) : Prop :=
  ∀ (N : Y.Modules) [N.IsQuasicoherent],
    Function.Bijective (fun b : N ⟶ R ↦ (pushforward f).map b ≫ t)

/-- The pairing induced by multiplication on the source of the trace. -/
def comparison (t : (pushforward f).obj R ⟶ W) :
    (pushforward f).obj R ⟶ (ihom (algebraSheaf f)).obj W :=
  MonoidalClosed.curry (projection f _ ≫
    (pushforward f).map ((pullbackPushforwardAdjunction f).counit.app R) ≫ t)

omit [IsAffineHom f] in
theorem comp_comparison (t : (pushforward f).obj R ⟶ W) (a : Q ⟶ (pushforward f).obj R) :
    a ≫ comparison f t = MonoidalClosed.curry (projection f Q ≫
      (pushforward f).map (((pullbackPushforwardAdjunction f).homEquiv Q R).symm a) ≫ t) := by
  rw [comparison, ← MonoidalClosed.curry_natural_left, ← Category.assoc,
    projection_natural, Category.assoc, Adjunction.homEquiv_counit, Functor.map_comp,
    Category.assoc]

omit [IsAffineHom f] in
theorem comparison_natural (t : (pushforward f).obj R ⟶ W) (s : (pushforward f).obj S ⟶ Z)
    (a : R ⟶ S) (b : W ⟶ Z) (e : (pushforward f).map a ≫ s = t ≫ b) :
    (pushforward f).map a ≫ comparison f s = comparison f t ≫ (ihom (algebraSheaf f)).map b := by
  rw [comp_comparison, Adjunction.homEquiv_counit, ← Functor.comp_map,
    (pullbackPushforwardAdjunction f).counit.naturality, Functor.id_map,
    Functor.map_comp, Category.assoc, e, comparison, ← MonoidalClosed.curry_natural_right,
    Category.assoc, Category.assoc]

theorem comparison_bijective [Q.IsQuasicoherent] (t : (pushforward f).obj R ⟶ W)
    (ht : Represents f t) :
    Function.Bijective (fun a : Q ⟶ (pushforward f).obj R ↦ a ≫ comparison f t) := by
  have h := ((ihom.adjunction (algebraSheaf f)).homEquiv Q W).bijective.comp
    ((Iso.homCongr (asIso (projection f Q)).symm (Iso.refl W)).bijective.comp
      ((ht ((pullback f).obj Q)).comp
        ((pullbackPushforwardAdjunction f).homEquiv Q R).symm.bijective))
  refine (show _ = (fun a : Q ⟶ (pushforward f).obj R ↦ a ≫ comparison f t) from ?_) ▸ h
  funext a
  rw [comp_comparison]
  simp only [Function.comp_apply, Iso.homCongr_apply, Iso.symm_inv, asIso_hom,
    Iso.refl_hom, Category.comp_id]
  rfl

theorem comparison_iso [R.IsQuasicoherent] [W.IsQuasicoherent]
    [(algebraSheaf f).IsFinitePresentation] (t : (pushforward f).obj R ⟶ W)
    (ht : Represents f t) : IsIso (comparison f t) := by
  have := isQuasicoherent_ihom_of_isFinitePresentation (algebraSheaf f) W
  obtain ⟨g, hg⟩ := (comparison_bijective f ((ihom (algebraSheaf f)).obj W) t ht).2 (𝟙 _)
  refine ⟨g, (comparison_bijective f ((pushforward f).obj R) t ht).1 ?_, hg⟩
  dsimp only at hg ⊢
  rw [Category.assoc, hg, Category.comp_id, Category.id_comp]

end Surfaces.Eff.FiniteDuality
