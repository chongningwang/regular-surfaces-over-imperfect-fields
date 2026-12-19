/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinarySingular
public import Surfaces.Eff.ActionBase

/-! # The tensor product on affine objects over a field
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

variable {k R S A : Type u} [Field k] [CommRing R] [CommRing S] [CommRing A]
  [Algebra k R] [Algebra k S] [Algebra k A]

theorem specMap_id (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    specMap (AlgHom.id k R) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  exact Spec.map_id (.of R)

theorem specMap_iso {f : R →ₐ[k] S} (h : Function.Bijective f) : IsIso (specMap f).left := by
  have : IsIso (CommRingCat.ofHom f.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h
  exact inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom f.toRingHom)))

@[expose] def specPair (k R S : Type u) [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] :
    SpecOver k (R ⊗[k] S) ⟶ SpecOver k R ⊗ SpecOver k S :=
  lift (specMap includeLeft) (specMap includeRight)

theorem specPair_left : (specPair k R S).left = (pullbackSpecIso k R S).inv := by
  apply Limits.pullback.hom_ext
  · rw [← Over.fst_left, ← Over.comp_left, specPair, lift_fst]
    exact (pullbackSpecIso_inv_fst k R S).symm
  · rw [← Over.snd_left, ← Over.comp_left, specPair, lift_snd]
    exact (pullbackSpecIso_inv_snd k R S).symm

instance specPair_iso : IsIso (specPair k R S).left := by
  rw [specPair_left]
  exact inferInstanceAs (IsIso (pullbackSpecIso k R S).inv)

theorem specPair_comp (f : R ⊗[k] S →ₐ[k] A) :
    specMap f ≫ specPair k R S =
      lift (specMap (f.comp includeLeft)) (specMap (f.comp includeRight)) := by
  rw [specPair, comp_lift, specMap_comp, specMap_comp]

end

end Surfaces.Eff
