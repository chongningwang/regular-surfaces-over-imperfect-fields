/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteProjection

/-! # Restriction of the finite dual to an affine chart -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open Scheme.Modules Opposite
namespace Surfaces.Eff.FiniteDuality
universe u
variable {X Y : Scheme.{u}}

variable (U : X.Opens) (W : X.Modules)

abbrev extend := (pushforward U.ι).obj ((restrictFunctor U.ι).obj W)

def extendEquiv (Q : X.Modules) : Local U Q W ≃ (Q ⟶ extend U W) :=
  (overEquiv U).fullyFaithfulFunctor.homEquiv.trans <|
    (Iso.homCongr ((overFunctorEquiv U).app Q) ((overFunctorEquiv U).app W)).trans
      ((restrictAdjunction U.ι).homEquiv _ _)

theorem extend_natural {P Q : X.Modules} (a : P ⟶ Q) (b : Local U Q W) :
    extendEquiv U W P (a.over U ≫ b) = a ≫ extendEquiv U W Q b := by
  simp only [extendEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Functor.FullyFaithful.homEquiv_apply, Functor.map_comp, Category.assoc]
  erw [← reassoc_of% ((overFunctorEquiv U).inv.naturality a),
    Adjunction.homEquiv_naturality_left]
  rfl

theorem extend_over {P : X.Modules} (a : P ⟶ W) :
    extendEquiv U W P (a.over U) = a ≫ (restrictAdjunction U.ι).unit.app W := by
  have e := extend_natural U W a (𝟙 _)
  rw [Category.comp_id] at e
  rw [e]
  congr 1

variable {U} (f : Y ⟶ X) [IsAffineHom f] [QuasiSeparatedSpace Y]

def pieceTrace (h : IsAffineOpen U) : (pushforward f).obj (piece f W h) ⟶ extend U W :=
  extendEquiv U W _ (pieceEquiv f W h _ (𝟙 _))

theorem pieceTrace_spec (h : IsAffineOpen U) {N : Y.Modules} [N.IsQuasicoherent]
    (a : N ⟶ piece f W h) :
    (pushforward f).map a ≫ pieceTrace W f h =
      extendEquiv U W _ (pieceEquiv f W h N a) := by
  rw [pieceTrace, ← extend_natural, ← pieceEquiv_natural, Category.comp_id]

theorem pieceTrace_represents (h : IsAffineOpen U) : Represents f (pieceTrace W f h) := by
  intro N _
  have e : (fun a : N ⟶ piece f W h ↦ (pushforward f).map a ≫ pieceTrace W f h) =
      ⇑((pieceEquiv f W h N).trans (extendEquiv U W _)) :=
    funext (pieceTrace_spec W f h)
  rw [e]
  exact Equiv.bijective _

variable (D : Cover X) (i : D.I)

/-- The projection of the kernel to one of the affine pieces. -/
def chartProjection : dual f W D ⟶ piece f W (D.aff i) :=
  Limits.kernel.ι (diff f W D) ≫ Limits.Pi.π (parts f W D) i

theorem chartProjection_trace :
    (pushforward f).map (chartProjection W f D i) ≫ pieceTrace W f (D.aff i) =
      counit f W D ≫ (restrictAdjunction (D.U i).ι).unit.app W := by
  rw [pieceTrace_spec, ← extend_over]
  exact congrArg (extendEquiv (D.U i) W _) ((exists_counit f W D).exists.choose_spec i).symm

theorem restrict_unit_iso (U : X.Opens) :
    IsIso ((restrictFunctor U.ι).map ((restrictAdjunction U.ι).unit.app W)) :=
  isIso_restrictFunctor_map_of_isIso_app _ U fun _ h ↦
    isIso_restrictAdjunction_unit_app_app _ _ (by rwa [U.opensRange_ι])

theorem restrict_ihom_unit_iso (U : X.Opens) (B : X.Modules) :
    IsIso ((restrictFunctor U.ι).map ((ihom B).map ((restrictAdjunction U.ι).unit.app W))) := by
  have := restrict_unit_iso W U
  rw [← isIso_comp_right_iff _ (((restrictFunctor U.ι).ihomComparison B).app (extend U W))]
  have h := ((restrictFunctor U.ι).ihomComparison B).naturality
    ((restrictAdjunction U.ι).unit.app W)
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h
  rw [h]
  infer_instance

variable [W.IsQuasicoherent] [(algebraSheaf f).IsFinitePresentation] [QuasiSeparatedSpace X]

theorem pushforward_chartProjection_iso :
    IsIso ((restrictFunctor (D.U i).ι).map ((pushforward f).map (chartProjection W f D i))) := by
  have : QuasiCompact (D.U i).ι := by
    have : IsAffine (D.U i).toScheme := D.aff i
    infer_instance
  have : (extend (D.U i) W).IsQuasicoherent := by unfold extend; infer_instance
  have h₁ := comparison_iso f (counit f W D) (bijective f W D)
  have h₂ := comparison_iso f (pieceTrace W f (D.aff i)) (pieceTrace_represents W f (D.aff i))
  have h₃ := restrict_ihom_unit_iso W (D.U i) (algebraSheaf f)
  have e := comparison_natural f _ _ _ _ (chartProjection_trace W f D i)
  rw [← isIso_comp_right_iff _ ((restrictFunctor (D.U i).ι).map
    (comparison f (pieceTrace W f (D.aff i)))), ← Functor.map_comp, e, Functor.map_comp]
  infer_instance

omit [QuasiSeparatedSpace Y] [QuasiSeparatedSpace X] [(algebraSheaf f).IsFinitePresentation] in
theorem restrict_iso_of_pushforward {M N : Y.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (a : M ⟶ N) (h : IsAffineOpen U)
    (ha : IsIso ((restrictFunctor U.ι).map ((pushforward f).map a))) :
    IsIso ((restrictFunctor (h.preimage f).fromSpec).map a) := by
  have e : IsIso ((restrictFunctor h.fromSpec).map ((pushforward f).map a)) := by
    rwa [isIso_restrictFunctor_map_iff_opensRange, h.opensRange_fromSpec]
  have e' := (NatIso.isIso_map_iff h.restrictFromSpecCompModuleSpecΓFunctorIso
    ((pushforward f).map a)).mp (by rw [Functor.comp_map]; infer_instance)
  have b : IsIso ((sectionsFunctor (f ⁻¹ᵁ U)).map a) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ((ConcreteCategory.isIso_iff_bijective
      ((sectionsFunctor U).map ((pushforward f).map a))).mp e')
  have hc := (chart (h.preimage f)).naturality a
  simp only [Functor.comp_map] at hc
  rw [← isIso_comp_left_iff ((chart (h.preimage f)).app M) _, ← hc]
  infer_instance

theorem chartProjection_iso :
    IsIso ((restrictFunctor ((D.aff i).preimage f).fromSpec).map (chartProjection W f D i)) :=
  restrict_iso_of_pushforward f _ (D.aff i) (pushforward_chartProjection_iso W f D i)

/-- Restricting the global dual recovers the affine coextension on this chart. -/
def chartEquiv :
    (restrictFunctor ((D.aff i).preimage f).fromSpec).obj (dual f W D) ≅
      tilde ((ModuleCat.coextendScalars (f.app (D.U i)).hom).obj
        ((sectionsFunctor (D.U i)).obj W)) :=
  have := chartProjection_iso W f D i
  asIso ((restrictFunctor ((D.aff i).preimage f).fromSpec).map (chartProjection W f D i)) ≪≫
    (asIso (restrictAdjunction ((D.aff i).preimage f).fromSpec).counit).app _

end Surfaces.Eff.FiniteDuality
