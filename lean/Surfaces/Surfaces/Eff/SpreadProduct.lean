/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SpreadFamily
public import Surfaces.Eff.OpenTranslate

/-! # A family over the generic parameter spreads over a nonempty open

Properness of the source projects the complement of the domain to a
closed set in the parameter space. This gives an open neighborhood on
which the map is defined on the whole product.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Family

variable {S : Scheme.{u}} {T A U X : Over S}

theorem product_integral (A X : Over S) [Smooth A.hom]
    [GeometricallyIrreducible A.hom] [IsIntegral X.left] :
    IsIntegral (A ⊗ X).left := by
  have : IrreducibleSpace (A ⊗ X).left := by rw [Over.tensorObj_left]; infer_instance
  have := reduced_product A X
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem dense_product (b : T ⟶ A) [IsIntegral A.left] [IsIntegral T.left]
    [Flat b.left] [IsPreimmersion b.left] [IsDominant b.left] (X : Over S)
    [Flat X.hom] [IsIntegral (A ⊗ X).left] :
    IsIntegral (T ⊗ X).left ∧ IsDominant (b ▷ X).left := by
  have sq := right_square b X
  have : Flat (b ▷ X).left := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsPreimmersion (b ▷ X).left := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Flat (fst A X).left := by rw [Over.fst_left]; infer_instance
  apply generic_embedding
  rw [Scheme.Pullback.range_fst_of_isPullback sq]
  exact ⟨_, b.left.genericPoint_eq_of_isDominant.trans
    (fst A X).left.genericPoint_eq_of_flat.symm⟩

theorem shrink (b : T ⟶ A) [IsProper X.hom] (V : (A ⊗ X).left.Opens)
    (mem : Set.range (b ▷ X).left ⊆ V) :
    ∃ (U : Over S) (j : U ⟶ A) (_ : IsOpenImmersion j.left)
      (l : T ⟶ U), l ≫ j = b ∧ Set.range (j ▷ X).left ⊆ V := by
  let q := (fst A X).left
  have : IsProper q := by unfold q; rw [Over.fst_left]; infer_instance
  let W : A.left.Opens :=
    ⟨(q '' (V : Set (A ⊗ X).left)ᶜ)ᶜ, (q.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  have sub : Set.range b.left ⊆ Set.range W.ι := by
    rw [W.range_ι]
    intro x hx
    rintro ⟨z, hz, rfl⟩
    apply hz
    apply mem
    rw [Scheme.Pullback.range_fst_of_isPullback (right_square b X)]
    exact hx
  let R := Over.mk (W.ι ≫ A.hom)
  let j : R ⟶ A := Over.homMk W.ι rfl
  let t := IsOpenImmersion.lift W.ι b.left sub
  have e : t ≫ W.ι = b.left := IsOpenImmersion.lift_fac ..
  have w : t ≫ R.hom = T.hom := by change t ≫ W.ι ≫ A.hom = _; rw [← Category.assoc, e, b.w]
  refine ⟨R, j, inferInstanceAs (IsOpenImmersion W.ι), Over.homMk t w,
    Over.OverMorphism.ext e, ?_⟩
  rw [Scheme.Pullback.range_fst_of_isPullback (right_square j X)]
  change q ⁻¹' Set.range W.ι ⊆ _
  rw [W.range_ι]
  exact fun y hy ↦ by_contra fun ny ↦ hy ⟨y, ny, rfl⟩

theorem spread [S.IsSeparated] [IsIntegral A.left] [IsIntegral T.left] [IsIntegral X.left]
    [Smooth A.hom] [GeometricallyIrreducible A.hom] [Flat X.hom] [IsProper X.hom]
    (b : T ⟶ A) [Flat b.left] [IsPreimmersion b.left] [IsDominant b.left]
    (f : T ⊗ X ⟶ X) :
    ∃ (U : Over S) (j : U ⟶ A) (_ : IsOpenImmersion j.left) (_ : Nonempty U.left)
      (l : T ⟶ U) (g : U ⊗ X ⟶ X), l ≫ j = b ∧ l ▷ X ≫ g = f := by
  have := product_integral A X
  obtain ⟨_, _⟩ := dense_product b X
  have : Flat (b ▷ X).left := MorphismProperty.of_isPullback (right_square b X).flip
    inferInstance
  have : IsPreimmersion (b ▷ X).left :=
    MorphismProperty.of_isPullback (right_square b X).flip inferInstance
  have := Scheme.IsSeparated.of_isSeparated X.hom
  obtain ⟨V, p, r, hp, hr, w⟩ := spread_preimmersion (A ⊗ X).hom X.hom f.left
    (i := (b ▷ X).left) (f.w.trans (b ▷ X).w.symm)
  have mem : Set.range (b ▷ X).left ⊆ V := by
    rw [← hp, ← V.range_ι]
    exact Set.range_comp_subset_range p V.ι
  obtain ⟨U, j, op, l, e, sub⟩ := shrink b V mem
  rw [← V.range_ι] at sub
  let v := IsOpenImmersion.lift V.ι (j ▷ X).left sub
  have hv : v ≫ V.ι = (j ▷ X).left := IsOpenImmersion.lift_fac ..
  have base : (v ≫ r) ≫ X.hom = (U ⊗ X).hom := by
    rw [Category.assoc, w, ← Category.assoc, hv, Over.w]
  refine ⟨U, j, op, ⟨l.left (Classical.arbitrary T.left)⟩, l,
    Over.homMk (v ≫ r) base, e, Over.OverMorphism.ext ?_⟩
  have lp : (l ▷ X).left ≫ v = p := by
    rw [← cancel_mono V.ι, Category.assoc, hv, hp, ← Over.comp_left, ← comp_whiskerRight, e]
  change (l ▷ X).left ≫ v ≫ r = f.left
  rw [← Category.assoc, lp, hr]

end Family

end Surfaces.Eff
