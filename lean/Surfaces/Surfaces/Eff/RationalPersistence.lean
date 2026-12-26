/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AffineRational

/-! # Persistence under projective modifications and vanishing on exceptional cycles -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {Y Z W : Scheme.{u}} [Y.Over (Spec (.of k))]
  [Z.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))] [IsProper (Z ↘ Spec (.of k))]
  [IsIntegral Y] [IsIntegral Z] [IsNormalScheme Z]

include k

theorem rational_closed_chart (π : Z ⟶ Y) [IsModification π]
    (dim : topologicalKrullDim Z = 2) (amp : HasAmpleLine Z)
    (U : Y.Opens) [Nonempty U] (aff : IsAffineOpen U) (rat : RationalModifications U.toScheme)
    (i : W ⟶ (π ⁻¹ᵁ U).toScheme) [IsClosedImmersion i] :
    Subsingleton (Cohomology (unit W) 1) := by
  obtain ⟨_, _, a, _, _⟩ := amp.finite_map (k := k)
  apply closed_h1 i
  · exact rational_pullback (isPullback_morphismRestrict π U).flip rat
  exact ResolutionDimensionOne.modification_vanishing dim a π U aff i.ker.sheaf 0

theorem rational_persistence (π : Z ⟶ Y) [IsModification π]
    (dim : topologicalKrullDim Y = 2) (amp : HasAmpleLine Y) (amp' : HasAmpleLine Z)
    (rat : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme)
    (A : Z.Opens) (ha : IsAffineOpen A) : RationalModifications A.toScheme := by
  have dz := ((IsModification.birational π).topologicalKrullDim_eq_of_locallyOfFiniteType
    (Z ↘ Spec (.of k)) (Y ↘ Spec (.of k))).trans dim
  have := isNoetherian_of_finiteType (Z ↘ Spec (.of k))
  apply rational_affine (Y := Z) (k := k) dz A
  intro D _ _ g _
  have := Modification.contraction g
  apply defect_zero_affine (k := k) dz g _ A ha
  obtain ⟨_, _, q, _, _⟩ := amp.finite_map (k := k)
  have fin := (noniso_finite (k := k) g dz).1
  obtain ⟨U, aff, mem, _⟩ := q.exists_isAffineOpen_superset_of_isAffineHom_isProjectiveOver k
    (W := ⊤) ((fin.image π).insert (genericPoint Y)) (Set.subset_univ _)
  have : Nonempty U := ⟨⟨_, mem (Set.mem_insert _ _)⟩⟩
  let V := π ⁻¹ᵁ U
  have cov : V ⊔ g.isoLocus = ⊤ :=
    top_unique fun z _ ↦ or_iff_not_imp_right.mpr fun h ↦ mem (.inr ⟨z, h, rfl⟩)
  let : V.toScheme.Over (Spec (.of k)) := ⟨V.ι ≫ Z ↘ Spec (.of k)⟩
  have : V.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  obtain ⟨e⟩ := defect_restrict (k := k) g V cov
  refine @Equiv.subsingleton _ _ e.toEquiv ?_
  have van : Subsingleton (Cohomology (unit (g ⁻¹ᵁ V).toScheme) 1) :=
    rational_pullback (isPullback_morphismRestrict (g ≫ π) U).flip (rat U aff)
  obtain ⟨_, _, a, _, _⟩ := amp'.finite_map (k := k)
  have top := ResolutionDimensionOne.modification_vanishing dz a π U aff (unit _) 0
  apply ProperExcision.defect_zero_of_edge
  · exact fun _ ↦ ⟨0, van.elim _ _⟩
  exact (cohomologyBaseLinearEquivOfIso k (contractionUnitIso (g ∣_ V)) 2).symm.toEquiv.subsingleton

end Surfaces.Eff
