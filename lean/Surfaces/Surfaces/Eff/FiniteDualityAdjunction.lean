/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.FiniteDuality

/-! # The right adjoint to affine pushforward on quasi-coherent sheaves -/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules Opposite
namespace Surfaces.Eff.FiniteDuality
universe u
variable {X Y : Scheme.{u}}

variable (f : Y ⟶ X) [IsAffineHom f]

def directImage : QuasicoherentSheaf Y ⥤ QuasicoherentSheaf X :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).lift
    ((SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι ⋙ pushforward f)
    fun N ↦ isQuasicoherent_pushforward N.obj f

variable [QuasiSeparatedSpace Y] (D : Cover X)

theorem dual_qc (W : X.Modules) : (dual f W D).IsQuasicoherent := inferInstance

def coextension (W : QuasicoherentSheaf X) : QuasicoherentSheaf Y :=
  ⟨dual f W.obj D, dual_qc f D W.obj⟩

def transpose (N : QuasicoherentSheaf Y) (W : QuasicoherentSheaf X) :
    ((directImage f).obj N ⟶ W) ≃ (N ⟶ coextension f D W) :=
  (Equiv.ofBijective (fun b : N ⟶ coextension f D W ↦
    ObjectProperty.homMk (X := (directImage f).obj N) (Y := W)
      ((pushforward f).map b.hom ≫ counit f W.obj D)) (by
    have h := bijective f W.obj D N.obj
    constructor
    · intro b c e
      exact ObjectProperty.hom_ext _ (h.1 (congrArg (·.hom) e))
    · intro t
      obtain ⟨b, hb⟩ := h.2 t.hom
      exact ⟨ObjectProperty.homMk b, ObjectProperty.hom_ext _ hb⟩)).symm

theorem transpose_natural (P N : QuasicoherentSheaf Y) (W : QuasicoherentSheaf X)
    (a : P ⟶ N) (t : (directImage f).obj N ⟶ W) :
    transpose f D P W ((directImage f).map a ≫ t) = a ≫ transpose f D N W t := by
  apply (transpose f D P W).symm.injective
  rw [Equiv.symm_apply_apply]
  apply ObjectProperty.hom_ext
  have e := congrArg (·.hom) ((transpose f D N W).symm_apply_apply t)
  change (pushforward f).map (transpose f D N W t).hom ≫ counit f W.obj D = t.hom at e
  change (pushforward f).map a.hom ≫ t.hom =
    (pushforward f).map (a.hom ≫ (transpose f D N W t).hom) ≫ counit f W.obj D
  erw [(pushforward f).map_comp, Category.assoc, e]

/-- The functor usually written f♭ in the finite case. -/
def upperFlat : QuasicoherentSheaf X ⥤ QuasicoherentSheaf Y :=
  Adjunction.rightAdjointOfEquiv (F := directImage f) (G_obj := coextension f D)
    (transpose f D) (transpose_natural f D)

def adjunction : directImage f ⊣ upperFlat f D :=
  Adjunction.adjunctionOfEquivRight (F := directImage f) (G_obj := coextension f D)
    (transpose f D) (transpose_natural f D)

theorem adjunction_counit (W : QuasicoherentSheaf X) :
    ((adjunction f D).counit.app W).hom = counit f W.obj D := by
  change (pushforward f).map (𝟙 (dual f W.obj D)) ≫ counit f W.obj D = _
  erw [(pushforward f).map_id, Category.id_comp]

/-- Under the affine chart comparison, the global counit evaluates the projected
functional at one. -/
theorem counit_apply (W : X.Modules) (i : D.I)
    (x : (sectionsFunctor (f ⁻¹ᵁ D.U i)).obj (dual f W D)) :
    localEquiv (D.aff i) _ W ((counit f W D).over (D.U i)) x =
      toChart ((D.aff i).preimage f) (dual f W D)
        ((ModuleCat.coextendScalars (f.app (D.U i)).hom).obj ((sectionsFunctor (D.U i)).obj W))
        (kernel.ι (diff f W D) ≫ Pi.π (parts f W D) i) x (1 : Γ(Y, f ⁻¹ᵁ D.U i)) := by
  have h := (exists_counit f W D).exists.choose_spec i
  change (counit f W D).over (D.U i) = pieceEquiv f W (D.aff i) (dual f W D)
    (kernel.ι (diff f W D) ≫ Pi.π (parts f W D) i) at h
  rw [h, pieceEquiv_apply]
  rfl

end Surfaces.Eff.FiniteDuality
