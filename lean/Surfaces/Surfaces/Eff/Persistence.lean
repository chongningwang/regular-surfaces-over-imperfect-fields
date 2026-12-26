/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupCohomology
public import TauCeti.AlgebraicGeometry.Gluing.Extension
public import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion

/-! # Persistence of rationality for modifications supported in a chart -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules

namespace Surfaces.Eff

universe u

variable {X Y D : Scheme.{u}}

theorem chart_h1 (A B : X.Opens) (cover : A ⊔ B = ⊤) (aff : IsAffineOpen (A ⊓ B))
    (van : Subsingleton (Cohomology (unit X) 1)) :
    Subsingleton (cohomologyOn (unit X) 1 A) := by
  have := subsingleton_cohomologyOn_succ_of_isAffineOpen (unit X) aff 0
  have top : Subsingleton (cohomologyOn (unit X) 1 (A ⊔ B)) := by
    rw [cover]
    exact (cohomologyOnTopLinearEquiv (unit X) 1).toEquiv.subsingleton
  suffices ∀ x : cohomologyOn (unit X) 1 A, x = 0 from
    ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro x
  obtain ⟨y, hy⟩ := (exact_mayerVietorisToProdLinear_mayerVietorisFromProdLinear
    (unit X) A B 1 (x, 0)).mp (Subsingleton.elim _ _)
  rw [top.elim y 0, map_zero] at hy
  exact (congrArg Prod.fst hy).symm

theorem extend_chart_h1 [IsIntegral Y] [IsNormalScheme Y]
    (U V : Y.Opens) [Nonempty U] [Nonempty V] (cover : U ⊔ V = ⊤)
    (localize : ∀ {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z]
      (g : Z ⟶ Y) [IsModification g] [IsIso (g ∣_ V)],
        Subsingleton (cohomologyOn (unit Z) 1 (g ⁻¹ᵁ U)))
    [IsIntegral D] [IsNormalScheme D]
    (f : D ⟶ U.toScheme) [IsModification f] [IsIso (f ∣_ U.ι ⁻¹ᵁ V)] :
    Subsingleton (Cohomology (unit D) 1) := by
  obtain ⟨Z, j, g, _, sq, iso, cov⟩ := U.ι.exists_isPullback_isIso_morphismRestrict V f
  have : MorphismProperty.ContainsIdentities @IsProper :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have : IsProper g := IsZariskiLocalAtTarget.of_isPullback_of_isIso_morphismRestrict
    (P := @IsProper) sq iso (by rw [Scheme.Opens.opensRange_ι]; exact cover) inferInstance
  have : IsNormalScheme Z := by
    apply IsNormalScheme.of_forall_exists_isOpenImmersion
    intro z
    have m : z ∈ j.opensRange ⊔ g ⁻¹ᵁ V := by rw [cov]; trivial
    rcases m with hz | hz
    · exact ⟨_, j, inferInstance, inferInstance, hz⟩
    have : IsNormalScheme V.toScheme := .of_isOpenImmersion V.ι
    exact ⟨_, (g ⁻¹ᵁ V).ι, inferInstance, .of_isOpenImmersion (g ∣_ V),
      by rw [Scheme.Opens.range_ι]; exact hz⟩
  have dense : Dense (g ⁻¹ᵁ V : Set Z) := by
    have d : Dense (j ⁻¹ᵁ g ⁻¹ᵁ V : Set D) := by
      apply (j ⁻¹ᵁ g ⁻¹ᵁ V).isOpen.dense
      rw [← Scheme.Hom.comp_preimage, ← sq.w, Scheme.Hom.comp_preimage]
      exact Set.Nonempty.preimage
        ⟨⟨genericPoint Y, Scheme.genericPoint_mem U⟩, Scheme.genericPoint_mem V⟩ f.surjective
    intro z
    have m : z ∈ j.opensRange ⊔ g ⁻¹ᵁ V := by rw [cov]; trivial
    rcases m with ⟨x, rfl⟩ | hz
    · exact closure_mono (Set.image_preimage_subset j (g ⁻¹ᵁ V : Set Z))
        (image_closure_subset_closure_image j.continuous ⟨x, d x, rfl⟩)
    exact subset_closure hz
  have : IsModification g := ⟨⟨V, V.isOpen.dense ⟨_, Scheme.genericPoint_mem V⟩, dense, iso⟩⟩
  have := (IsModification.birational g).irreducibleSpace
  have := isIntegral_of_irreducibleSpace_of_isReduced Z
  have e := Scheme.preimage_opensRange_of_isPullback sq
  rw [Scheme.Opens.opensRange_ι] at e
  have hv := localize g
  rw [e] at hv
  let e := cohomologyOnOpensRangeIso j (unit Z) 1 ≪≫
    (cohomologyFunctor _ 1).mapIso (restrictUnitIso j)
  exact e.addCommGroupIsoToAddEquiv.symm.toEquiv.subsingleton

theorem RationalModifications.chart_with (h : RationalModifications X)
    [IsIntegral Y] [IsNormalScheme Y] (π : Y ⟶ X) [IsModification π]
    (U V : Y.Opens) [Nonempty U] [Nonempty V] (cover : U ⊔ V = ⊤)
    (localize : ∀ {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z]
      (g : Z ⟶ Y) [IsModification g] [IsIso (g ∣_ V)],
      Subsingleton (Cohomology (unit Z) 1) →
        Subsingleton (cohomologyOn (unit Z) 1 (g ⁻¹ᵁ U)))
    [IsIntegral D] [IsNormalScheme D]
    (f : D ⟶ U.toScheme) [IsModification f] [IsIso (f ∣_ U.ι ⁻¹ᵁ V)] :
    Subsingleton (Cohomology (unit D) 1) := by
  apply extend_chart_h1 U V cover _ f
  intro Z _ _ g _ _
  exact localize g (h (g ≫ π))

/-- Extend a modification by the identity and descend vanishing to its source.
Only the intersection of the two opens has to be affine. -/
theorem RationalModifications.chart (h : RationalModifications X)
    [IsIntegral Y] [IsNormalScheme Y] (π : Y ⟶ X) [IsModification π]
    (U V : Y.Opens) [Nonempty U] [Nonempty V] (cover : U ⊔ V = ⊤)
    (aff : IsAffineOpen (U ⊓ V)) [IsIntegral D] [IsNormalScheme D]
    (f : D ⟶ U.toScheme) [IsModification f] [IsIso (f ∣_ U.ι ⁻¹ᵁ V)] :
    Subsingleton (Cohomology (unit D) 1) := by
  apply h.chart_with π U V cover _ f
  intro Z _ _ g _ iso van
  have inter : IsAffineOpen (g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.preimage_inf]
    have := g.le_isoLocus_iff.mp (inf_le_right.trans (g.le_isoLocus_iff.mpr iso) :
      U ⊓ V ≤ g.isoLocus)
    have : IsAffine (U ⊓ V : Y.Opens).toScheme := aff
    exact IsAffine.of_isIso (g ∣_ (U ⊓ V))
  apply chart_h1 _ _ _ inter van
  rw [← Scheme.Hom.preimage_sup, cover, Scheme.Hom.preimage_top]

end Surfaces.Eff
