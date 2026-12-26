/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteCoherence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-! # Base change of the multiplication pairing of a finite dual -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open Scheme.Modules Opposite
namespace Surfaces.Eff.FiniteDuality
universe u
variable {X Y : Scheme.{u}}

open CategoryTheory.Functor.OplaxMonoidal

variable {X' Y' : Scheme.{u}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X} {p : Y' ⟶ Y}

theorem tensor_ext {M N P : X.Modules} {a b : M ⊗ N ⟶ P}
    (h : ∀ (U : X.Opens) (x : Γ(M, U)) (y : Γ(N, U)),
      a.app U (μ (sectionsFunctor U) M N (x ⊗ₜ y)) =
      b.app U (μ (sectionsFunctor U) M N (x ⊗ₜ y))) : a = b := by
  refine TauCeti.SheafOfModules.tensor_hom_ext (R := X.sheaf) (M := M) (N := N) (P := P) ?_
  ext U z
  change Γ(M, U.unop) ⊗[Γ(X, U.unop)] Γ(N, U.unop) at z
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact h U.unop x y
  | add x y hx hy => erw [map_add, map_add, hx, hy]

theorem tensor_map_app {M N P Q : X.Modules} (a : M ⟶ P) (b : N ⟶ Q)
    (U : X.Opens) (x : Γ(M, U)) (y : Γ(N, U)) :
    (a ⊗ₘ b).app U (μ (sectionsFunctor U) M N (x ⊗ₜ y)) =
      μ (sectionsFunctor U) P Q (a.app U x ⊗ₜ b.app U y) :=
  congr($(μ_natural (sectionsFunctor U) a b) (x ⊗ₜ y)).symm

/-- The uncurried internal Hom comparison. -/
def pairing (f : Y ⟶ X) {R : Y.Modules} {W : X.Modules} (t : (pushforward f).obj R ⟶ W) :
    algebraSheaf f ⊗ (pushforward f).obj R ⟶ W :=
  projection f _ ≫ (pushforward f).map ((pullbackPushforwardAdjunction f).counit.app R) ≫ t

theorem pairing_apply (f : Y ⟶ X) {R : Y.Modules} {W : X.Modules}
    (t : (pushforward f).obj R ⟶ W) (U : X.Opens) (b : Γ(Y, f ⁻¹ᵁ U)) (x : Γ(R, f ⁻¹ᵁ U)) :
    (pairing f t).app U (μ (sectionsFunctor U) (algebraSheaf f) ((pushforward f).obj R)
      (b ⊗ₜ[Γ(X, U)] x)) = t.app U (b • x) := by
  have e := pullbackPushforwardAdjunction_homEquiv_app_apply f
    ((pullbackPushforwardAdjunction f).counit.app R) U x
  have e' := (pullbackPushforwardAdjunction f).homEquiv_symm_id R
  rw [Equiv.symm_apply_eq] at e'
  erw [← e'] at e
  let c : (pullback f).obj ((pushforward f).obj R) ⟶ R :=
    (pullbackPushforwardAdjunction f).counit.app R
  apply congrArg (fun y : Γ(R, f ⁻¹ᵁ U) ↦ t.app U y)
  exact (congrArg (c.app (f ⁻¹ᵁ U)) (projection_tmul f ((pushforward f).obj R) U b x)).trans
    ((c.app_smul b (f.pullbackSections ((pushforward f).obj R) U x)).trans
      (congrArg (fun y : Γ(R, f ⁻¹ᵁ U) ↦ b • y) e.symm))

def algebraChange (w : CommSq p f' f g) :
    (pullback g).obj (algebraSheaf f) ⟶ algebraSheaf f' :=
  (pushforwardBaseChange w).app (𝟙_ Y.Modules) ≫ (pushforward f').map (pullbackObjUnitIso p).hom

theorem unit_pull (p : Y' ⟶ Y) (U : Y.Opens) (b : Γ(Y, U)) :
    (pullbackObjUnitIso p).hom.app (p ⁻¹ᵁ U) (p.pullbackSections (𝟙_ Y.Modules) U b) =
      p.app U b := by
  have h := p.pullbackObjUnitIso_hom_app_pullbackSections_ε U b
  simp only [sectionsFunctor_ε] at h
  exact h

theorem pull_smul (p : Y' ⟶ Y) (M : Y.Modules) (U : Y.Opens) (V : Y'.Opens)
    (h : V = p ⁻¹ᵁ U) (b : Γ(Y, U)) (x : Γ(M, U)) :
    ((pullback p).obj M).presheaf.map (eqToHom h).op (p.pullbackSections M U (b • x)) =
      (show Γ(Y', V) from (pullbackObjUnitIso p).hom.app V
        (((pullback p).obj (𝟙_ Y.Modules)).presheaf.map (eqToHom h).op
          (p.pullbackSections (𝟙_ Y.Modules) U b))) •
      (show Γ((pullback p).obj M, V) from ((pullback p).obj M).presheaf.map (eqToHom h).op
        (p.pullbackSections M U x)) := by
  subst V
  have h₁ (N : Y.Modules) (s : Γ(N, U)) :
      ((pullback p).obj N).presheaf.map (eqToHom (rfl : p ⁻¹ᵁ U = p ⁻¹ᵁ U)).op
        (p.pullbackSections N U s) = p.pullbackSections N U s := by
    rw [eqToHom_refl, op_id, ((pullback p).obj N).presheaf.map_id]
    rfl
  erw [h₁ M (b • x), h₁ (𝟙_ Y.Modules) b, h₁ M x, unit_pull p U b]
  exact (p.pullbackSections M U).map_smulₛₗ b x

theorem change_smul (w : CommSq p f' f g) (M : Y.Modules) (U : X.Opens)
    (b : Γ(Y, f ⁻¹ᵁ U)) (x : Γ(M, f ⁻¹ᵁ U)) :
    ((pushforwardBaseChange w).app M).app (g ⁻¹ᵁ U)
      (g.pullbackSections ((pushforward f).obj M) U (b • x)) =
    (show Γ(Y', f' ⁻¹ᵁ g ⁻¹ᵁ U) from
      (algebraChange w).app (g ⁻¹ᵁ U) (g.pullbackSections (algebraSheaf f) U b)) •
    (show Γ((pullback p).obj M, f' ⁻¹ᵁ g ⁻¹ᵁ U) from
      ((pushforwardBaseChange w).app M).app (g ⁻¹ᵁ U)
        (g.pullbackSections ((pushforward f).obj M) U x)) := by
  unfold algebraChange algebraSheaf
  rw [Hom.comp_app, ConcreteCategory.comp_apply]
  erw [pushforwardBaseChange_app_app_pullbackSections w M U (b • x),
    pushforwardBaseChange_app_app_pullbackSections w M U x,
    pushforwardBaseChange_app_app_pullbackSections w (𝟙_ Y.Modules) U b]
  exact pull_smul p M _ _ (by rw [← Scheme.Hom.comp_preimage, ← w.w,
    Scheme.Hom.comp_preimage]) b x

variable (w : CommSq p f' f g) {R : Y.Modules} {W : X.Modules}

theorem pull_tensor_ext {M N : X.Modules} {P : X'.Modules}
    {a b : (pullback g).obj (M ⊗ N) ⟶ P}
    (h : ∀ (U : X.Opens) (x : Γ(M, U)) (y : Γ(N, U)),
      a.app (g ⁻¹ᵁ U) (g.pullbackSections (M ⊗ N) U (μ (sectionsFunctor U) M N (x ⊗ₜ y))) =
      b.app (g ⁻¹ᵁ U) (g.pullbackSections (M ⊗ N) U (μ (sectionsFunctor U) M N (x ⊗ₜ y)))) :
    a = b := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  exact tensor_ext fun U x y ↦
    (pullbackPushforwardAdjunction_homEquiv_app_apply g a U _).trans
      ((h U x y).trans (pullbackPushforwardAdjunction_homEquiv_app_apply g b U _).symm)

theorem pairing_change (t : (pushforward f).obj R ⟶ W)
    (s : (pushforward f').obj ((pullback p).obj R) ⟶ (pullback g).obj W)
    (e : (pushforwardBaseChange w).app R ≫ s = (pullback g).map t) :
    δ (pullback g) (algebraSheaf f) ((pushforward f).obj R) ≫
      (algebraChange w ⊗ₘ (pushforwardBaseChange w).app R) ≫ pairing f' s =
        (pullback g).map (pairing f t) := by
  apply pull_tensor_ext
  intro U b x
  let V := g ⁻¹ᵁ U
  let y := g.pullbackSections (algebraSheaf f) U b
  let z := g.pullbackSections ((pushforward f).obj R) U x
  let c : Γ(Y', f' ⁻¹ᵁ V) := (algebraChange w).app V y
  let u : Γ((pullback p).obj R, f' ⁻¹ᵁ V) := ((pushforwardBaseChange w).app R).app V z
  let r : Γ(Y, f ⁻¹ᵁ U) := b
  let m : Γ(R, f ⁻¹ᵁ U) := x
  have he := congr($(e).app V (g.pullbackSections ((pushforward f).obj R) U (r • m)))
  refine Eq.trans (congrArg (((algebraChange w ⊗ₘ (pushforwardBaseChange w).app R) ≫
      pairing f' s).app V) (g.δ_app_pullbackSections_μ (algebraSheaf f) U
        ((pushforward f).obj R) b x)) ?_
  refine Eq.trans (congrArg ((pairing f' s).app V)
    (tensor_map_app (algebraChange w) ((pushforwardBaseChange w).app R) V y z)) ?_
  refine (pairing_apply f' s V c u).trans ?_
  refine (congrArg (fun q : Γ((pullback p).obj R, f' ⁻¹ᵁ V) ↦ s.app V q)
    (change_smul w R U r m).symm).trans (he.trans ?_)
  exact (g.pullbackSections_naturality _ U t _).trans
    ((congrArg (g.pullbackSections W U) (pairing_apply f t U r m).symm).trans
      (g.pullbackSections_naturality _ U (pairing f t) _).symm)

open MonoidalClosed

theorem curry_change {B M : X.Modules} [B.IsQuasicoherent] {C N : X'.Modules}
    (a : (pullback g).obj B ⟶ C) (b : (pullback g).obj M ⟶ N)
    (t : B ⊗ M ⟶ W) (s : C ⊗ N ⟶ (pullback g).obj W)
    (e : δ (pullback g) B M ≫ (a ⊗ₘ b) ≫ s = (pullback g).map t) :
    b ≫ curry s ≫ (pre a).app _ =
      (pullback g).map (curry t) ≫ (pullbackIhomComparison B g).app W := by
  rw [curry_pre_app, ← curry_natural_left, curry_eq_iff, uncurry_eq, whiskerLeft_comp,
    Category.assoc, whiskerLeft_pullbackIhomComparison_app_comp_ev]
  apply (cancel_epi (δ (pullback g) B M)).mp
  rw [δ_natural_right_assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp,
    ← uncurry_eq, uncurry_curry, ← e, tensorHom_def', Category.assoc]

theorem comparison_change [IsAffineHom f] (t : (pushforward f).obj R ⟶ W)
    (s : (pushforward f').obj ((pullback p).obj R) ⟶ (pullback g).obj W)
    (e : (pushforwardBaseChange w).app R ≫ s = (pullback g).map t) :
    (pushforwardBaseChange w).app R ≫ comparison f' s ≫ (pre (algebraChange w)).app _ =
      (pullback g).map (comparison f t) ≫ (pullbackIhomComparison (algebraSheaf f) g).app W :=
  curry_change (algebraChange w) ((pushforwardBaseChange w).app R) (pairing f t)
    (pairing f' s) (pairing_change w t s e)

end Surfaces.Eff.FiniteDuality
