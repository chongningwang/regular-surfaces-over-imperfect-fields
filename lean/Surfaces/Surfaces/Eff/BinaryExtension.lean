/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SpecPair

/-! # Binary charts as open immersions after extension of scalars
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Algebra.TensorProduct
open scoped TensorProduct

noncomputable section

namespace Binary

variable {k : Type u} [Field k] (D : Binary k) (i : Fin 2)
  {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

@[expose] def incl : SpecOver k (D.Chart i) ⟶ D.obj := (D.ι i).asOver _

instance incl_open : IsOpenImmersion (D.incl i).left := D.ι_open i

@[expose] def atChart (f : D.Chart i →ₐ[k] R) : SpecOver k R ⟶ D.obj :=
  specMap f ≫ D.incl i

theorem comp_atChart (f : D.Chart i →ₐ[k] R) (g : R →ₐ[k] S) :
    specMap g ≫ D.atChart i f = D.atChart i (g.comp f) := by
  rw [atChart, ← Category.assoc, specMap_comp, atChart]

variable (R)

@[expose] def extChart : SpecOver k ((D.base R).Chart i) ⟶ SpecOver k R ⊗ D.obj :=
  specMap ((D.fromTensor i R).restrictScalars k) ≫ specPair k R (D.Chart i) ≫
    (SpecOver k R ◁ D.incl i)

instance extChart_open : IsOpenImmersion (D.extChart i R).left := by
  have a : IsIso (specMap ((D.fromTensor i R).restrictScalars k)).left :=
    specMap_iso (D.chartEquiv i R).bijective
  have b : IsOpenImmersion (SpecOver k R ◁ D.incl i).left :=
    MorphismProperty.of_isPullback (Family.left_square (SpecOver k R) (D.incl i)).flip inferInstance
  rw [extChart, Over.comp_left, Over.comp_left]
  infer_instance

@[reassoc] theorem extChart_fst :
    D.extChart i R ≫ fst _ _ = specMap (IsScalarTower.toAlgHom k R ((D.base R).Chart i)) := by
  rw [extChart, Category.assoc, Category.assoc, whiskerLeft_fst, specPair, lift_fst, specMap_comp]
  apply congrArg specMap
  exact AlgHom.ext fun a ↦ (D.fromTensor i R).commutes a

@[reassoc] theorem extChart_snd :
    D.extChart i R ≫ snd _ _ = D.atChart i (D.toBase i R) := by
  rw [extChart, Category.assoc, Category.assoc, whiskerLeft_snd, specPair, lift_snd_assoc,
    ← Category.assoc, specMap_comp, atChart]
  exact congrArg (fun f ↦ specMap f ≫ D.incl i) (AlgHom.ext (D.from_right i R))

end Binary

end

end Surfaces.Eff
