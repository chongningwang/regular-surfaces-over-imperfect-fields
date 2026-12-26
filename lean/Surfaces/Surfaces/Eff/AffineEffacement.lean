/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FlatComposition
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine

/-! # Effacement by a finite affine cover of a separated scheme -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules CategoryTheory.Limits

namespace Surfaces.Eff

universe u

variable {X Y : Scheme.{u}}

private theorem unit_mono {ι : Type u} (U : ι → X.Opens) (cover : iSup U = ⊤)
    (q : Y ⟶ X) (i : ∀ j, (U j).toScheme ⟶ Y) (fac : ∀ j, i j ≫ q = (U j).ι)
    (M : X.Modules) : Mono ((pullbackPushforwardAdjunction q).unit.app M) := by
  constructor
  intro N a b e
  change N ⟶ M at a b
  have eq : (Scheme.Modules.pullback q).map a = (Scheme.Modules.pullback q).map b := by
    apply ((pullbackPushforwardAdjunction q).homEquiv N _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    simp only [← Functor.comp_map, ← NatTrans.naturality, Functor.id_map]
    exact e
  apply hom_ext_of_iSup_eq_top U cover
  intro j
  have h : (Scheme.Modules.pullback (i j ≫ q)).map a =
      (Scheme.Modules.pullback (i j ≫ q)).map b := by
    rw [← cancel_epi ((pullbackComp (i j) q).hom.app N),
      ← NatTrans.naturality, ← NatTrans.naturality, Functor.comp_map, Functor.comp_map, eq]
  rw [fac j] at h
  erw [← cancel_mono ((restrictFunctorIsoPullback (U j).ι).hom.app M),
    NatTrans.naturality, NatTrans.naturality, h]

theorem effaceQC (X : Scheme.{u}) [X.IsSeparated] [CompactSpace X] : EffaceQC X := by
  intro M _ n
  let C := FiniteDuality.affineCover X
  let V := fun j ↦ (C.U j).toScheme
  have : ∀ j, IsAffine (V j) := fun j ↦ C.aff j
  let q : (∐ V) ⟶ X := Limits.Sigma.desc (fun j ↦ (C.U j).ι)
  have : IsAffine (∐ V) := by infer_instance
  have : IsAffineHom q := IsAffineHom.of_comp q (terminal.from X)
  let N := (Scheme.Modules.pullback q).obj M
  refine ⟨(pushforward q).obj N, (pullbackPushforwardAdjunction q).unit.app M,
    unit_mono C.U C.covers q (Limits.Sigma.ι V) (fun j ↦ Limits.Sigma.ι_comp_desc _ j) M,
    inferInstance, ?_⟩
  have := subsingleton_cohomology_succ_of_isAffine N n
  let e := q.cohomologyPushforwardIsoOfIsAffineHom N (n + 1)
  exact Function.Injective.subsingleton (ConcreteCategory.bijective_of_isIso e.hom).injective

end Surfaces.Eff
