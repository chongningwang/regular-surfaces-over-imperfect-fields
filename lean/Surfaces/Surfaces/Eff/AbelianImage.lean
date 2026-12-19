/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ActionBase
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
public import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange

/-! # A group law on the image of a map of abelian varieties

Translate the image of the identity to the identity. Rigidity makes the
translated map a homomorphism. Schematic dominance and its stability under
flat base change allow descent of all three operations to the image.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {C D P : Over (Spec (.of k))}

theorem product_schematic (d : C ⟶ D) [IsSchemeTheoreticallyDominant d.left]
    [QuasiCompact d.left] : IsSchemeTheoreticallyDominant (d ⊗ₘ d).left := by
  have : Flat (fst D C).left := by rw [Over.fst_left]; infer_instance
  have : Flat (snd D D).left := by rw [Over.snd_left]; infer_instance
  have := IsSchemeTheoreticallyDominant.of_isPullback (Family.right_square d C).flip
  have := IsSchemeTheoreticallyDominant.of_isPullback (Family.left_square D d).flip
  rw [tensorHom_def, Over.comp_left]
  infer_instance

variable [GrpObj C] [GrpObj P]

theorem image_group_of_hom (d : C ⟶ D) (i : D ⟶ P) [IsClosedImmersion i.left]
    [IsSchemeTheoreticallyDominant d.left] [QuasiCompact d.left] [IsMonHom (d ≫ i)] :
    Nonempty (GrpObj D) := by
  have := product_schematic d
  refine ⟨TauCeti.GroupScheme.grpObjOfClosedImmersion i ?_ ?_ ?_⟩
  · rw [← IsMonHom.one_hom (d ≫ i), ← Category.assoc]
    exact (η[C] ≫ d).left.le_ker_comp i.left
  · rw [← (d ⊗ₘ d).left.ker_comp_of_isSchemeTheoreticallyDominant,
      ← Over.comp_left, ← Category.assoc, tensorHom_comp_tensorHom,
      ← IsMonHom.mul_hom (d ≫ i), ← Category.assoc]
    exact (μ[C] ≫ d).left.le_ker_comp i.left
  · rw [← d.left.ker_comp_of_isSchemeTheoreticallyDominant (i ≫ ι[P]).left, ← Over.comp_left,
      ← Category.assoc, ← GrpObj.inv_hom, ← Category.assoc]
    exact (ι[C] ≫ d).left.le_ker_comp i.left

theorem image_group [IsProper C.hom] [GeometricallyIntegral C.hom] [LocallyOfFiniteType P.hom]
    (d : C ⟶ D) (i : D ⟶ P) [IsClosedImmersion i.left]
    [IsSchemeTheoreticallyDominant d.left] [QuasiCompact d.left] :
    Nonempty (GrpObj D) := by
  let z := η[C] ≫ d ≫ i
  let e := GrpObj.mulRight z
  have : IsClosedImmersion (i ≫ e.inv).left := by rw [Over.comp_left]; infer_instance
  have : IsMonHom (d ≫ i ≫ e.inv) := by
    apply isMonHom_of_one_hom
    rw [← Category.assoc d, ← Category.assoc, ← cancel_mono e.hom, Category.assoc,
      e.inv_hom_id, Category.comp_id]
    change z = η[P] ≫ (GrpObj.mulRight z).hom
    suffices z = lift η[P] z ≫ μ[P] by simpa [GrpObj.mulRight_hom, comp_lift_assoc]
    rw [show η[P] = (1 : 𝟙_ _ ⟶ P) from by simp [CategoryTheory.Hom.one_def]]
    exact (one_mul z).symm
  exact image_group_of_hom d (i ≫ e.inv)

variable {X Y : Scheme.{u}} {π : Y ⟶ Spec (.of k)}

theorem geometric_image (d : X ⟶ Y) [IsSchemeTheoreticallyDominant d] [QuasiCompact d]
    (gi : GeometricallyIntegral (d ≫ π)) : GeometricallyIntegral π := by
  constructor
  intro K _ v Z fst snd sq
  let t := IsPullback.of_hasPullback d fst
  have : Flat fst := MorphismProperty.of_isPullback sq.flip inferInstance
  have := IsSchemeTheoreticallyDominant.of_isPullback t
  have := gi.geometrically_isIntegral _ _ _ (t.paste_vert sq)
  have := IsSchemeTheoreticallyDominant.isReduced (Limits.pullback.snd d fst)
  have := (Limits.pullback.snd d fst).irreducibleSpace_of_isDominant
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Surfaces.Eff
