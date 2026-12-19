/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SpreadFamily
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-! # The graph of an isomorphism on dense flat preimmersions

Each projection is proper. A rational inverse spreads to an actual inverse
over a dense open, making both projections modifications.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u
open TopologicalSpace

variable {V X Y S : Scheme.{u}}

theorem modification_of_dense_section [X.IsSeparated] [Y.IsSeparated] [IsIntegral V]
    [IsIntegral X] [IsIntegral Y] (p : Y ⟶ X) [IsProper p]
    (d : V ⟶ Y) [IsDominant d] (i : V ⟶ X) [Flat i] [IsPreimmersion i] [IsDominant i]
    (e : d ≫ p = i) : IsModification p := by
  obtain ⟨U, j, g, hj, hg, w⟩ := spread_preimmersion (𝟙 X) p d
    (i := i) (e.trans (Category.comp_id _).symm)
  rw [Category.comp_id] at w
  have sq := isPullback_morphismRestrict p U
  let t := sq.lift (𝟙 U.toScheme) g (by rw [Category.id_comp, w])
  have fst : t ≫ (p ∣_ U) = 𝟙 _ := sq.lift_fst _ _ _
  have snd : t ≫ (p ⁻¹ᵁ U).ι = g := sq.lift_snd _ _ _
  have : IsDominant (j ≫ g) := by rw [hg]; infer_instance
  have : IsDominant g := IsDominant.of_comp j g
  have : IsDominant (t ≫ (p ⁻¹ᵁ U).ι) := by rw [snd]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion t (p ⁻¹ᵁ U).ι
  have : IsReduced (p ⁻¹ᵁ U).toScheme := isReduced_of_isOpenImmersion (p ⁻¹ᵁ U).ι
  have := Scheme.IsSeparated.of_isSeparated (p ⁻¹ᵁ U).ι
  have inv : (p ∣_ U) ≫ t = 𝟙 _ := by
    apply ext_of_isDominant t
    rw [← Category.assoc, fst, Category.id_comp, Category.comp_id]
  let x := genericPoint V
  refine ⟨⟨U, U.isOpen.dense ⟨_, (j x).property⟩, (p ⁻¹ᵁ U).isOpen.dense ⟨d x, ?_⟩,
    ⟨t, inv, fst⟩⟩⟩
  change (d ≫ p) x ∈ U
  rw [e, ← hj]
  exact (j x).property

theorem dense_graph [S.IsSeparated] [IsIntegral V] [IsIntegral X] [IsIntegral Y]
    [NoetherianSpace X] (a : X ⟶ S) (b : Y ⟶ S) [IsProper a] [IsProper b]
    (i : V ⟶ X) [Flat i] [IsPreimmersion i] [IsDominant i]
    (j : V ⟶ Y) [Flat j] [IsPreimmersion j] [IsDominant j] (e : i ≫ a = j ≫ b) :
    ∃ (G : Scheme.{u}) (_ : IsIntegral G) (m : G ⟶ Limits.pullback a b)
      (_ : IsClosedImmersion m) (d : V ⟶ G),
      IsModification (m ≫ Limits.pullback.fst _ _) ∧
      IsModification (m ≫ Limits.pullback.snd _ _) ∧
      d ≫ m ≫ Limits.pullback.fst _ _ = i ∧ d ≫ m ≫ Limits.pullback.snd _ _ = j := by
  have : NoetherianSpace V := i.isEmbedding.isInducing.noetherianSpace
  let f := Limits.pullback.lift i j e
  have := Scheme.IsSeparated.of_isSeparated a
  have := Scheme.IsSeparated.of_isSeparated b
  have := Scheme.IsSeparated.of_isSeparated
    (f.imageι ≫ Limits.pullback.fst a b ≫ a)
  have l : f.toImage ≫ f.imageι ≫ Limits.pullback.fst a b = i := by
    rw [← Category.assoc, f.toImage_imageι, Limits.pullback.lift_fst]
  have r : f.toImage ≫ f.imageι ≫ Limits.pullback.snd a b = j := by
    rw [← Category.assoc, f.toImage_imageι, Limits.pullback.lift_snd]
  exact ⟨f.image, inferInstance, f.imageι, inferInstance, f.toImage,
    modification_of_dense_section _ _ i l, modification_of_dense_section _ _ j r, l, r⟩

end Surfaces.Eff
