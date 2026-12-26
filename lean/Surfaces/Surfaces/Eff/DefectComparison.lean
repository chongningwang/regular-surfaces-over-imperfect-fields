/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AffineDefect
public import Surfaces.Eff.SupportRestriction
public import Surfaces.Eff.DefectCriterion
public import Surfaces.Eff.MaximalModel
import all Surfaces.Eff.MaximalModel
public import Surfaces.Eff.ChartPersistence

/-! # Further modifications of a projective model of maximal defect -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X Y Z W : Scheme.{u}}

theorem defect_restrict [Y.Over (Spec (.of k))] (f : Z ⟶ Y)
    (U : Y.Opens) [U.toScheme.Over (Spec (.of k))] [U.ι.IsOver (Spec (.of k))]
    (cov : U ⊔ f.isoLocus = ⊤) :
    Nonempty (Γ((f.higherDirectImage 1).obj (unit Z), ⊤) ≃ₗ[k]
      Γ(((f ∣_ U).higherDirectImage 1).obj (unit (f ⁻¹ᵁ U).toScheme), ⊤)) := by
  obtain ⟨e⟩ := restrict_near_support _ _ _ k cov (zero_on_iso f (unit Z))
  let a := (f.higherDirectImageRestrictIso U 1).app (unit Z) ≪≫
    ((f ∣_ U).higherDirectImage 1).mapIso (restrictUnitIso (f ⁻¹ᵁ U).ι)
  exact ⟨e.trans ((cohomologyZeroBaseLinearEquiv k _ _).symm.trans
    ((cohomologyBaseLinearEquivOfIso k a 0).trans (cohomologyZeroBaseLinearEquiv k _ _)))⟩

theorem defect_chart [Y.Over (Spec (.of k))] (f : Z ⟶ Y) [IsModification f]
    (U : Y.Opens) [U.toScheme.Over (Spec (.of k))] [U.ι.IsOver (Spec (.of k))]
    [(f ⁻¹ᵁ U).toScheme.Over (Spec (.of k))] [(f ∣_ U).IsOver (Spec (.of k))]
    (aff : IsAffineOpen U) (cov : U ⊔ f.isoLocus = ⊤) :
    Nonempty (Γ((f.higherDirectImage 1).obj (unit Z), ⊤) ≃ₗ[k]
      Cohomology (unit (f ⁻¹ᵁ U).toScheme) 1) := by
  have : IsAffine U.toScheme := aff
  obtain ⟨a⟩ := defect_restrict (k := k) f U cov
  obtain ⟨b⟩ := affine_defect k (f ∣_ U) (unit _)
  exact ⟨a.trans b⟩

theorem defect_comparison [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
    (π : Z ⟶ Y) [IsModification π] [π.IsOver (Spec (.of k))]
    (g : W ⟶ Z) [IsModification g] [IsContraction g]
    (U : Y.Opens) (aff : IsAffineOpen U) (cov : U ⊔ π.isoLocus = ⊤)
    (cov' : U ⊔ (g ≫ π).isoLocus = ⊤) (covg : π ⁻¹ᵁ U ⊔ g.isoLocus = ⊤)
    (top : Subsingleton (Cohomology (unit (π ⁻¹ᵁ U).toScheme) 2))
    [FiniteDimensional k Γ((π.higherDirectImage 1).obj (unit Z), ⊤)]
    [FiniteDimensional k Γ(((g ≫ π).higherDirectImage 1).obj (unit W), ⊤)]
    (le : Module.finrank k Γ(((g ≫ π).higherDirectImage 1).obj (unit W), ⊤) ≤
      Module.finrank k Γ((π.higherDirectImage 1).obj (unit Z), ⊤)) :
    Subsingleton Γ((g.higherDirectImage 1).obj (unit W), ⊤) := by
  let V := π ⁻¹ᵁ U
  let : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ Y ↘ Spec (.of k)⟩
  have : U.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  let : V.toScheme.Over (Spec (.of k)) := ⟨(π ∣_ U) ≫ U.toScheme ↘ Spec (.of k)⟩
  have : (π ∣_ U).IsOver (Spec (.of k)) := ⟨rfl⟩
  have : V.ι.IsOver (Spec (.of k)) := by
    constructor
    change _ = (π ∣_ U) ≫ U.ι ≫ Y ↘ Spec (.of k)
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc,
      HomIsOver.comp_over (f := π) (S := Spec (.of k))]
  let ow : (g ⁻¹ᵁ V).toScheme.Over (Spec (.of k)) :=
    ⟨(g ∣_ V) ≫ V.toScheme ↘ Spec (.of k)⟩
  have : (g ∣_ V).IsOver (Spec (.of k)) := ⟨rfl⟩
  let : ((g ≫ π) ⁻¹ᵁ U).toScheme.Over (Spec (.of k)) := ow
  have : ((g ≫ π) ∣_ U).IsOver (Spec (.of k)) := by
    constructor
    rw [morphismRestrict_comp]
    exact Category.assoc (g ∣_ V) (π ∣_ U) (U.toScheme ↘ Spec (.of k))
  obtain ⟨a⟩ := defect_chart (k := k) π U aff cov
  obtain ⟨b⟩ := defect_chart (k := k) (g ≫ π) U aff cov'
  obtain ⟨c⟩ := defect_restrict (k := k) g V covg
  have := Module.Finite.equiv a
  have : FiniteDimensional k (Cohomology (unit (g ⁻¹ᵁ V).toScheme) 1) := Module.Finite.equiv b
  rw [b.finrank_eq, a.finrank_eq] at le
  have := ProperExcision.defect_zero_of_rank (g ∣_ V) k le top
  exact c.toEquiv.subsingleton

theorem HeightCover.zero_above_maximum [X.Over (Spec (.of k))]
    {p : ℕ} [Fact p.Prime] [CharP k p] (b : HeightCover k X p) (r : RegularSurface k X)
    [IsIntegral Z] [IsNormalScheme Z] (π : Z ⟶ b.Y) [IsModification π] (amp : HasAmpleLine Z)
    [IsIntegral W] [IsNormalScheme W] (g : W ⟶ Z) [IsModification g]
    (le : b.defect (g ≫ π) ≤ b.defect π) :
    Subsingleton Γ((g.higherDirectImage 1).obj (unit W), ⊤) := by
  let : Z.Over (Spec (.of b.F)) := ⟨π ≫ b.Y ↘ Spec (.of b.F)⟩
  have : π.IsOver (Spec (.of b.F)) := ⟨rfl⟩
  have : IsProper (Z ↘ Spec (.of b.F)) :=
    inferInstanceAs (IsProper (π ≫ b.Y ↘ Spec (.of b.F)))
  have dim := ((IsModification.birational π).topologicalKrullDim_eq_of_locallyOfFiniteType
    (Z ↘ Spec (.of b.F)) (b.Y ↘ Spec (.of b.F))).trans (b.dimension r)
  have := isNoetherian_of_finiteType (Z ↘ Spec (.of b.F))
  have := isNoetherian_of_finiteType (b.Y ↘ Spec (.of b.F))
  have s := (noniso_finite (k := b.F) π (b.dimension r)).1
  have t := (noniso_finite (k := b.F) (g ≫ π) (b.dimension r)).1
  have u := (noniso_finite (k := b.F) g dim).1
  obtain ⟨_, _, q, _, _⟩ := HasAmpleLine.finite_map (k := b.F) (b.ample r)
  obtain ⟨U, aff, mem, _⟩ := q.exists_isAffineOpen_superset_of_isAffineHom_isProjectiveOver b.F
    (W := ⊤) ((s.union t).union (u.image π)) (Set.subset_univ _)
  have cov : U ⊔ π.isoLocus = ⊤ :=
    top_unique fun y _ ↦ or_iff_not_imp_right.mpr fun h ↦ mem (.inl (.inl h))
  have cov' : U ⊔ (g ≫ π).isoLocus = ⊤ :=
    top_unique fun y _ ↦ or_iff_not_imp_right.mpr fun h ↦ mem (.inl (.inr h))
  have covg : π ⁻¹ᵁ U ⊔ g.isoLocus = ⊤ :=
    top_unique fun z _ ↦ or_iff_not_imp_right.mpr fun h ↦ mem (.inr ⟨z, h, rfl⟩)
  obtain ⟨_, bound⟩ := b.global_bound r
  have := (bound π).1
  have := (bound (g ≫ π)).1
  have := Modification.contraction g
  obtain ⟨_, _, a, _, _⟩ := amp.finite_map (k := b.F)
  exact defect_comparison (k := b.F) π g U aff cov cov' covg
    (ResolutionDimensionOne.modification_vanishing dim a π U aff (unit _) 0) le

theorem defect_zero_affine [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [IsIntegral Y] [IsNormalScheme Y] [IsIntegral W]
    (dim : topologicalKrullDim Y = 2) (g : W ⟶ Y) [IsModification g]
    (van : Subsingleton Γ((g.higherDirectImage 1).obj (unit W), ⊤))
    (U : Y.Opens) (aff : IsAffineOpen U) :
    Subsingleton (cohomologyOn (unit W) 1 (g ⁻¹ᵁ U)) := by
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  obtain ⟨fin, cl⟩ := noniso_finite (k := k) g dim
  let S := (g.isoLocus : Set Y)ᶜ ∩ (U : Set Y)
  have closed : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    exact (fin.inter_of_left _).isClosed_biUnion (fun y hy ↦ cl y hy.1)
  let V : Y.Opens := ⟨Sᶜ, closed.isOpen_compl⟩
  have cov : U ⊔ V = ⊤ :=
    top_unique fun y _ ↦ or_iff_not_imp_left.mpr fun h a ↦ h a.2
  have le : U ⊓ V ≤ g.isoLocus := fun _ hy ↦ by_contra fun h ↦ hy.2 ⟨h, hy.1⟩
  have := sections_of_cover k _ U V cov (zero_sections_below (zero_on_iso g _) le) van
  exact (g.higherDirectImageSectionsAddEquiv (unit W) 1 aff).toEquiv.subsingleton

/-- One projective normal model works for every further projective normal modification
and every affine chart on the model. -/
theorem HeightCover.projective_vanishing_model [X.Over (Spec (.of k))]
    {p : ℕ} [Fact p.Prime] [CharP k p] (b : HeightCover k X p) (r : RegularSurface k X) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z) (π : Z ⟶ b.Y),
      IsModification π ∧ HasAmpleLine Z ∧
      ∀ {D : Scheme.{u}} [IsIntegral D] [IsNormalScheme D] (g : D ⟶ Z)
        [IsModification g], HasAmpleLine D → ∀ U : Z.Opens, IsAffineOpen U →
          Subsingleton (cohomologyOn (unit D) 1 (g ⁻¹ᵁ U)) := by
  obtain ⟨Z, i, n, π, m, amp, maximal⟩ := b.maximal_model r
  refine ⟨Z, i, n, π, m, amp, ?_⟩
  intro D _ _ g _ a U aff
  let : Z.Over (Spec (.of b.F)) := ⟨π ≫ b.Y ↘ Spec (.of b.F)⟩
  have : IsProper (Z ↘ Spec (.of b.F)) :=
    inferInstanceAs (IsProper (π ≫ b.Y ↘ Spec (.of b.F)))
  have dim := ((IsModification.birational π).topologicalKrullDim_eq_of_locallyOfFiniteType
    (Z ↘ Spec (.of b.F)) (b.Y ↘ Spec (.of b.F))).trans (b.dimension r)
  exact defect_zero_affine (k := b.F) dim g
    (b.zero_above_maximum r π amp g (maximal (g ≫ π) a)) U aff

end Surfaces.Eff
