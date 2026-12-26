/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.LocalGenus
public import Surfaces.Geonormal.StalkDifferentials
public import Surfaces.Geonormal.SliceBlowup
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import Mathlib.RingTheory.Jacobson.Ring

/-! # The local genus dichotomy at a singular closed point of a surface -/

public section
noncomputable section

namespace Surfaces.Geonormal.Taylor

open AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [LocallyOfFiniteType (X ↘ Spec (.of K))] {x : X}

include K in
/-- A closed point on an integral surface has a two-dimensional local ring. -/
theorem surface_stalk_dim [IsIntegral X] (dim : topologicalKrullDim X = 2)
    (closed : IsClosed ({x} : Set X)) : ringKrullDim (X.presheaf.stalk x) = 2 := by
  have h := coheight_add_height_eq_topologicalKrullDim K x
  rw [dim, TauCeti.height_eq_topologicalKrullDim_closure_singleton, closed.closure_eq] at h
  have h0 : topologicalKrullDim ({x} : Set X) = 0 := by
    refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) ?_
    rw [← closed.closure_eq, ← TauCeti.height_eq_topologicalKrullDim_closure_singleton]
    exact WithBot.coe_le_coe.mpr zero_le
  rw [h0, add_zero] at h
  rwa [ringKrullDim_stalk_eq_coheight]

/-- On an affine neighborhood the closed point gives a maximal ideal, so its
residue field is a finite type field algebra. -/
theorem closed_residue_surjective [IsAlgClosed K] (closed : IsClosed ({x} : Set X)) :
    Function.Surjective (algebraMap K (X.residueField x)) := by
  obtain ⟨R, g, _, y, φ, hφ, rfl, hR⟩ := (X ↘ Spec (.of K)).exists_isOpenImmersion_finiteType x
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType K R := hR
  have hc : IsClosed ({y} : Set (Spec R)) := by
    rw [← Set.image_singleton] at closed
    simpa only [g.isOpenEmbedding.injective.preimage_image] using closed.preimage g.continuous
  have : y.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mp hc
  have := y.isPrime
  have : Algebra.FiniteType K y.asIdeal.ResidueField :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom K R y.asIdeal.ResidueField)
      y.asIdeal.algebraMap_residueField_surjective
  have := finite_of_finite_type_of_isJacobsonRing K y.asIdeal.ResidueField
  let e := g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y
  intro z
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)
    (K := y.asIdeal.ResidueField)).surjective (e z)
  exact ⟨a, e.injective ((e.commutes a).trans ha)⟩

theorem closed_residue_lift [IsAlgClosed K] (closed : IsClosed ({x} : Set X))
    (z : X.presheaf.stalk x) :
    ∃ a : K, z - algebraMap K (X.presheaf.stalk x) a ∈ maximalIdeal _ := by
  let R := X.presheaf.stalk x
  obtain ⟨a, ha⟩ := closed_residue_surjective K closed (residue R z)
  refine ⟨a, ?_⟩
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
  exact ha.symm

/-- In dimension two the embedding codimension is positive at a singular point. -/
theorem singular_embedding {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (dim : ringKrullDim R = 2) (sing : ¬ IsRegularLocalRing R) :
    1 ≤ (maximalIdeal R).spanFinrank - 2 ∧
      (maximalIdeal R).spanFinrank = (maximalIdeal R).spanFinrank - 2 + 2 := by
  have h : ¬ (maximalIdeal R).spanFinrank ≤ 2 := by
    intro le
    apply sing
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [dim]
    exact_mod_cast le
  omega

/-- Theorem 8.3 in terms of the stalk of a singular closed point. Either integrality of
the completion or the punctured differential bound excludes a formal double crossing. -/
theorem surface_point_genus [IsAlgClosed K] [IsIntegral X] {p g : ℕ} [CharP K p]
    (large : 7 ≤ p) (dim : topologicalKrullDim X = 2)
    (closed : IsClosed ({x} : Set X)) (sing : ¬ IsRegularLocalRing (X.presheaf.stalk x))
    (D : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x))
    {t : X.presheaf.stalk x} (ht : t ∈ maximalIdeal _) (hit : D t = 1)
    (ci : OnePresentation K (X.presheaf.stalk x)
      ((maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2))
    (resolve : SurfacePrincipalizations K (X.presheaf.stalk x)
      ((maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2) (2 * (p / 6)) g)
    (regular : IsDomain (Hat (X.presheaf.stalk x)) ∨
      PuncturedDifferentialBound K (X.presheaf.stalk x) :=
      by exact Or.inl inferInstance) :
    HasTypeACompletion K (X.presheaf.stalk x) ∨ p / 6 ≤ g := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have localDim := surface_stalk_dim K dim closed
  obtain ⟨hc, emb⟩ := singular_embedding localDim sing
  have hp := (CharP.char_is_prime_or_zero K p).resolve_right (by omega)
  exact local_genus_of_one_presentation hp large hc D (closed_residue_lift K closed)
    ht hit localDim emb ci resolve regular

/-- Normality and the dimension formula give the required differential bound
on the punctured spectrum of the stalk. -/
theorem normal_surface_point_genus [IsNormalScheme X] [IsAlgClosed K] [IsIntegral X]
    {p g : ℕ} [CharP K p]
    (large : 7 ≤ p) (dim : topologicalKrullDim X = 2)
    (closed : IsClosed ({x} : Set X)) (sing : ¬ IsRegularLocalRing (X.presheaf.stalk x))
    (D : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x))
    {t : X.presheaf.stalk x} (ht : t ∈ maximalIdeal _) (hit : D t = 1)
    (ci : OnePresentation K (X.presheaf.stalk x)
      ((maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2))
    (resolve : SurfacePrincipalizations K (X.presheaf.stalk x)
      ((maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2) (2 * (p / 6)) g) :
    HasTypeACompletion K (X.presheaf.stalk x) ∨ p / 6 ≤ g := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  exact surface_point_genus K large dim closed sing D ht hit ci resolve
    (Or.inr (punctured_of_normal K (surface_stalk_dim K dim closed)
      (surface_residue_bound K x dim)))

/-- Theorem 8.3 with the geometric input expressed by models over the slice blowups.
Hartogs extension and the exceptional divisor supply the principalization data. -/
theorem genus_of_blowup_models [IsNormalScheme X] [IsAlgClosed K] [IsIntegral X]
    {p g : ℕ} [CharP K p]
    (large : 7 ≤ p) (dim : topologicalKrullDim X = 2)
    (closed : IsClosed ({x} : Set X)) (sing : ¬ IsRegularLocalRing (X.presheaf.stalk x))
    (D : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x))
    {t : X.presheaf.stalk x} (ht : t ∈ maximalIdeal _) (hit : D t = 1)
    (ci : OnePresentation K (X.presheaf.stalk x)
      ((maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2))
    (models : SurfaceBlowupModels K (X.presheaf.stalk x)
      ((maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2) (2 * (p / 6)) g) :
    HasTypeACompletion K (X.presheaf.stalk x) ∨ p / 6 ≤ g := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  exact normal_surface_point_genus K large dim closed sing D ht hit ci
    (models.principalizations (surface_stalk_dim K dim closed))

/-- The local dichotomy from regular resolutions of the slice blowups with
prescribed first cohomology. The section over the puncture is derived. -/
theorem genus_of_slice_resolutions [IsNormalScheme X] [IsAlgClosed K] [IsIntegral X]
    {p g : ℕ} [CharP K p]
    (large : 7 ≤ p) (dim : topologicalKrullDim X = 2)
    (closed : IsClosed ({x} : Set X)) (sing : ¬ IsRegularLocalRing (X.presheaf.stalk x))
    (D : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x))
    {t : X.presheaf.stalk x} (ht : t ∈ maximalIdeal _) (hit : D t = 1)
    (ci : OnePresentation K (X.presheaf.stalk x)
      ((maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2))
    (resolve : SurfaceSliceResolutions K (X.presheaf.stalk x)
      ((maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2) (2 * (p / 6)) g) :
    HasTypeACompletion K (X.presheaf.stalk x) ∨ p / 6 ≤ g := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  exact genus_of_blowup_models K large dim closed sing D ht hit ci
    (resolve.models (surface_stalk_dim K dim closed))

end Surfaces.Geonormal.Taylor
