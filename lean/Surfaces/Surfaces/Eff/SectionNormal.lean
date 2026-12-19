/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryFiber
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Section
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

/-! # A singular fiber along a section detects non-normality
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable (k : Type u) [Field k] {Y B : Scheme.{u}}
  [Y.Over (Spec (.of k))] [B.Over (Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] [LocallyOfFiniteType (B ↘ Spec (.of k))]
  [IrreducibleSpace Y] [IrreducibleSpace B]
  {f : Y ⟶ B} [IsSeparated f] [LocallyOfFinitePresentation f]
  {σ : B ⟶ Y}

include k in
theorem smooth_generic_section [IsNormalScheme Y] [TauCeti.AlgebraicGeometry.IsRegular B]
    (dy : topologicalKrullDim Y = 2) (db : topologicalKrullDim B = 1)
    (e : σ ≫ f = 𝟙 B) : σ (genericPoint B) ∈ f.smoothLocus := by
  have := σ.isClosedImmersion_of_comp_eq_id e
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have a := coheight_add_height_eq_topologicalKrullDim k (genericPoint B)
  rw [Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint, WithBot.coe_zero, zero_add, db] at a
  have b := coheight_add_height_eq_topologicalKrullDim k (σ (genericPoint B))
  rw [σ.height_apply_eq_height, a, dy] at b
  have u : Order.coheight (σ (genericPoint B)) + 1 = (1 : ℕ∞) + 1 := by
    apply WithBot.coe_injective
    rw [WithBot.coe_add, WithBot.coe_add, WithBot.coe_one, b]
    norm_num
  have codim : Order.coheight (σ (genericPoint B)) = 1 := by
    exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp u.le)
      ((ENat.add_le_add_iff_right ENat.one_ne_top).mp u.ge)
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ codim
  exact f.mem_smoothLocus_of_isRegularLocalRing e _

include k in
theorem nonnormal_of_singular_section [TauCeti.AlgebraicGeometry.IsRegular B]
    (dy : topologicalKrullDim Y = 2) (db : topologicalKrullDim B = 1)
    (e : σ ≫ f = 𝟙 B) {F T : Scheme.{u}} [TauCeti.AlgebraicGeometry.IsRegular T]
    {a : F ⟶ Y} {p : F ⟶ T} {b : T ⟶ B} (sq : IsPullback a p f b)
    (x : F) (hx : a x = σ (genericPoint B))
    (bad : ¬ IsRegularLocalRing (F.presheaf.stalk x)) : ¬ IsNormalScheme Y := by
  intro normal
  let V := a ⁻¹ᵁ f.smoothLocus
  have m : x ∈ V := show a x ∈ f.smoothLocus from
    hx.symm ▸ smooth_generic_section k dy db e
  have t := (isPullback_morphismRestrict a f.smoothLocus).paste_vert sq
  have : Smooth (V.ι ≫ p) := MorphismProperty.of_isPullback t inferInstance
  have r : TauCeti.AlgebraicGeometry.IsRegular V :=
    TauCeti.AlgebraicGeometry.IsRegular.of_smooth (V.ι ≫ p)
  exact bad ((isRegularLocalRing_stalk_iff_of_isOpenImmersion V.ι ⟨x, m⟩).mpr
    (r.isRegularLocalRing_stalk _))

end Surfaces.Eff
