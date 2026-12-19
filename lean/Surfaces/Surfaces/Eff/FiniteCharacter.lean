/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-! # Every character of a finite group scheme has finite order

Passing to the Hopf spectrum realizes characters as group-like elements.
These are linearly independent, and the coordinate algebra has finite
dimension.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open TauCeti

variable {k : Type u} [Field k] {H J : Over (Spec (.of k))} [GrpObj H] [GrpObj J]
  {χ : Γ(H.left, ⊤)ˣ}

theorem IsCharacter.comp (h : IsCharacter H χ) (g : J ⟶ H) [IsMonHom g] :
    IsCharacter J (unitMap g.left χ) := by
  intro T s t
  rw [← unitMap_comp, ← unitMap_comp, ← unitMap_comp, ← Over.comp_left, ← Over.comp_left,
    ← Over.comp_left, MonObj.mul_comp, h]

theorem IsCharacter.hopf_finite {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Module.Finite k A] {u : Γ(Spec (.of A), ⊤)ˣ}
    (h : IsCharacter ((Spec (.of A)).asOver (Spec (.of k))) u) : IsOfFinOrder u := by
  let g : GroupLike k A := ⟨_, h.groupLike⟩
  have : Finite (GroupLike k A) := (linearIndep_groupLikeVal (R := k) (A := A)).finite
  obtain ⟨n, hn, eq⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite g)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, (specUnit A).injective ?_⟩
  rw [map_pow, map_one]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact (GroupLike.val_pow g n).symm.trans (congrArg GroupLike.val eq)

/-- A finite group scheme presented as the spectrum of a finite Hopf algebra. -/
structure HopfModel (H : Over (Spec (.of k))) [GrpObj H] where
  A : CommHopfAlgCat.{u} k
  finite : Module.Finite k A
  iso : Grp.mk ((Spec (.of A)).asOver (Spec (.of k))) ≅ Grp.mk H

theorem hopfModel (H : Over (Spec (.of k))) [GrpObj H] [IsFinite H.hom] :
    Nonempty (HopfModel H) := by
  let G : AffineGroupSchemeCat (.of k) :=
    ⟨Grp.mk H, (affineGroupSchemeProperty_iff _).mpr (isAffine_of_isAffineHom H.hom)⟩
  let A := ((commHopfAlgCatOpEquivAffineGroupSchemeCat (.of k)).inverse.obj G).unop
  have e : (hopfSpec (.of k)).obj (.op A) ≅ Grp.mk H :=
    AffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso k G
  refine ⟨A, (moduleFinite_iff_isFinite_hopfSpec k A).mpr ?_, ?_⟩
  · let i : ((hopfSpec (.of k)).obj (.op A)).X ≅ H := (Grp.forget _).mapIso e
    rw [← Over.w i.hom]
    change IsFinite (i.hom.left ≫ H.hom)
    infer_instance
  · rw [hopfSpec_obj_eq_asOver] at e
    exact e

theorem IsCharacter.finite [IsFinite H.hom] (h : IsCharacter H χ) : IsOfFinOrder χ := by
  obtain ⟨A, fin, iso⟩ := hopfModel H
  let i : (Spec (.of A)).asOver (Spec (.of k)) ≅ H := (Grp.forget _).mapIso iso
  have eq : IsCharacter ((Spec (.of A)).asOver (Spec (.of k))) (unitMap i.hom.left χ) :=
    h.comp (J := (Spec (.of A)).asOver (Spec (.of k))) iso.hom.hom.hom
  have inj : Function.Injective (unitMap i.hom.left) := by
    apply Function.LeftInverse.injective (g := unitMap i.inv.left)
    intro z
    rw [← unitMap_comp, ← Over.comp_left, i.inv_hom_id, Over.id_left, unitMap_id]
  exact inj.isOfFinOrder_iff.mp (hopf_finite eq)

end Surfaces.Eff
