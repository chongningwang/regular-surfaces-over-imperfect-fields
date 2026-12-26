/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteTransport
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-! # Tensoring the finite dual with a vector bundle -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff.FiniteDuality

universe u

variable {X Y : Scheme.{u}}

abbrev qc (X : Scheme.{u}) := SheafOfModules.isQuasicoherent X.ringCatSheaf

def twist (E : FiniteLocallyFreeSheaf X) : QuasicoherentSheaf X ⥤ QuasicoherentSheaf X :=
  (qc X).lift ((qc X).ι ⋙ tensorLeft E.obj) fun N ↦
    have : E.obj.IsQuasicoherent := ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E).property
    isQuasicoherent_tensorObj X E.obj N.obj

def twistAdj (E : FiniteLocallyFreeSheaf X) : twist E.dual ⊣ twist E :=
  letI := E.exactPairingObjDual
  (tensorLeftAdjunction E.obj E.dual.obj).restrictFullyFaithful
    (qc X).fullyFaithfulι (qc X).fullyFaithfulι (Iso.refl _) (Iso.refl _)

variable (f : Y ⟶ X) [IsFinite f] [QuasiSeparatedSpace Y] (D : Cover X)

def twistProjection (E : FiniteLocallyFreeSheaf X) :
    directImage f ⋙ twist E.dual ≅
      twist ((FiniteLocallyFreeSheaf.pullback f).obj E).dual ⋙ directImage f := by
  let b := (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso
    (FiniteLocallyFreeSheaf.pullbackDualIso f E)
  let e := FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f E.dual ≪≫
    Functor.isoWhiskerRight ((curriedTensor Y.Modules).mapIso b) (pushforward f)
  exact ((qc X).fullyFaithfulι.whiskeringRight (QuasicoherentSheaf Y)).preimageIso
    (Functor.isoWhiskerLeft (qc Y).ι e)

/-- Taking right adjoints of the projection formula commutes the twist
past finite duality. -/
def twistIso (E : FiniteLocallyFreeSheaf X) :
    twist E ⋙ upperFlat f D ≅ upperFlat f D ⋙ twist ((FiniteLocallyFreeSheaf.pullback f).obj E) :=
  Adjunction.rightAdjointUniq
    (((adjunction f D).comp (twistAdj E)).ofNatIsoLeft (twistProjection f E))
    ((twistAdj ((FiniteLocallyFreeSheaf.pullback f).obj E)).comp (adjunction f D))

/-- A generator of the relative dual identifies the finite dual of a
vector bundle with its pullback. -/
def generatedIso (E : FiniteLocallyFreeSheaf X)
    (e : (𝟙_ Y.Modules) ≅ dual f (𝟙_ X.Modules) D) :
    dual f E.obj D ≅ (pullback f).obj E.obj := by
  let W : QuasicoherentSheaf X := ⟨𝟙_ X.Modules, inferInstance⟩
  let b := (qc Y).ι.mapIso ((twistIso f D E).app W)
  let a : ((FiniteLocallyFreeSheaf.pullback f).obj E).obj ≅ (pullback f).obj E.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E)
  have : E.obj.IsQuasicoherent := ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E).property
  exact mapIso D f (ρ_ E.obj).symm ≪≫ b ≪≫ tensorIso a e.symm ≪≫ ρ_ _

end Surfaces.Eff.FiniteDuality
