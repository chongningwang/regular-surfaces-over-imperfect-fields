/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Projective.ContractCurve

/-! # The maximal ideal at the contracted point -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]

open RegularSurface IsLocalRing

/-- Two functions spanning the cotangent space on an affine chart
suffice for the maximal ideal of the stalk. -/
theorem nakayama {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (j : R →+* A) (J : Ideal R) (eq : J.map j = maximalIdeal A)
    (pair : ∃ a ∈ J, ∃ b ∈ J, J ≤ Ideal.span {a, b} ⊔ J ^ 2) :
    (maximalIdeal A).spanFinrank ≤ 2 := by
  obtain ⟨a, ha, b, hb, le⟩ := pair
  have small : Ideal.span {a, b} ≤ J :=
    Ideal.span_le.mpr (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
  have gen := Ideal.map_mono (f := j) le
  rw [Ideal.map_sup, Ideal.map_pow, eq, pow_two] at gen
  have e : maximalIdeal A = (Ideal.span {a, b}).map j := by
    apply le_antisymm
    · exact Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
        (ringJacobson_eq_maximalIdeal A).ge gen
    · exact (Ideal.map_mono small).trans eq.le
  rw [e, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite
    ((Set.finite_singleton (j b)).insert (j a))).trans
      ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))

namespace Image

variable {i : CodimensionOnePoint X} (B : Image k (prime i) (i : X))

instance : B.Y.Over (Spec (.of k)) := B.over
instance : IsProper (B.Y ↘ Spec (.of k)) := B.proper
instance : IsIntegral B.Y := B.integral
instance : IsIso (B.f.app B.W) := B.sections

abbrev point : B.W := ⟨B.f (i : X), B.mem⟩

/-- On the image chart, the prime ideal at the contracted point consists
exactly of functions restricting to zero along E. -/
theorem prime_ideal (first : (prime i).IsExceptionalCurveOfFirstKind) :
    (B.aff.primeIdealOf B.point).asIdeal =
      Ideal.comap (B.f.app B.W).hom ((prime i).sections (B.f ⁻¹ᵁ B.W)) := by
  have := first.isIntegral_subscheme
  let I := prime i
  ext r
  rw [Ideal.mem_comap, Scheme.IdealSheafData.mem_sections_iff, ← basicOpen_eq_bot_iff,
    ← Scheme.preimage_basicOpen, ← Scheme.preimage_basicOpen]
  rw [← not_iff_not, ← B.aff.mem_basicOpen_iff_notMem_primeIdealOf]
  constructor
  · intro hx empty
    have hp : (i : X) ∈ (I.support : Set X) := (B.fibre i).mp rfl
    obtain ⟨y, hy⟩ := (show (i : X) ∈ Set.range I.subschemeι by rwa [I.range_subschemeι])
    have h : y ∈ I.subschemeι ⁻¹ᵁ B.f ⁻¹ᵁ B.Y.basicOpen r := by
      change B.f (I.subschemeι y) ∈ B.Y.basicOpen r
      rw [hy]
      exact hx
    rw [empty] at h
    exact h
  · intro ne
    obtain ⟨y, hy⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp ne
    change B.f (I.subschemeι y) ∈ B.Y.basicOpen r at hy
    have eq := (B.fibre (I.subschemeι y)).mpr (show I.subschemeι y ∈ (I.support : Set X) by
      rw [← I.range_subschemeι]
      exact ⟨y, rfl⟩)
    rw [eq] at hy
    exact hy

/-- The maximal ideal of the image stalk is the extension of the ideal
of functions vanishing along the exceptional curve on the inverse chart. -/
theorem maximal (first : (prime i).IsExceptionalCurveOfFirstKind) :
    ∃ j : Γ(X, B.f ⁻¹ᵁ B.W) →+* B.Y.presheaf.stalk (B.f (i : X)),
      ((prime i).sections (B.f ⁻¹ᵁ B.W)).map j =
        maximalIdeal (B.Y.presheaf.stalk (B.f (i : X))) := by
  let y := B.point
  let A := B.Y.presheaf.stalk y.val
  let _ := B.Y.presheaf.algebra_section_stalk y
  have := B.aff.isLocalization_stalk y
  let g := algebraMap Γ(B.Y, B.W) A
  let e := (asIso (B.f.app B.W)).commRingCatIsoToRingEquiv
  refine ⟨g.comp e.symm.toRingHom, ?_⟩
  have eq : ((prime i).sections (B.f ⁻¹ᵁ B.W)).map e.symm.toRingHom =
      (B.aff.primeIdealOf y).asIdeal := by
    rw [B.prime_ideal first]
    exact Ideal.map_symm e
  rw [← Ideal.map_map, eq]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal _ A

/-- A pair spanning the ideal modulo its square suffices for regularity. -/
theorem generators (first : (prime i).IsExceptionalCurveOfFirstKind)
    (pair : let J := (prime i).sections (B.f ⁻¹ᵁ B.W)
      ∃ a ∈ J, ∃ b ∈ J, J ≤ Ideal.span {a, b} ⊔ J ^ 2) :
    (maximalIdeal (B.Y.presheaf.stalk (B.f (i : X)))).spanFinrank ≤ 2 := by
  have := isNoetherian_of_finiteType (B.Y ↘ Spec (.of k))
  obtain ⟨j, eq⟩ := B.maximal first
  exact nakayama j _ eq pair

end Image

/-- It remains to span the ideal of E modulo its square on supporting
charts. The projective morphism and the isomorphism away from E are supplied here. -/
theorem castelnuovo (h : RegularSurface k X)
    (span : ∀ i, (prime i).IsExceptionalCurveOfFirstKind → ∀ V, SupportingChart h i V →
      let J := (prime i).sections V
      ∃ a ∈ J, ∃ b ∈ J, J ≤ Ideal.span {a, b} ⊔ J ^ 2) :
    Castelnuovo k X := by
  intro i first
  obtain ⟨B, chart⟩ := contract_chart h first
  exact ⟨B.Y, B.over, B.integral, B.proper, B.ample, B.f, B.comm, B.U, B.complement,
    fun x eq ↦ (prime_mem i x).mp ((B.fibre x).mp eq), B.iso,
    B.generators first (span i first _ chart)⟩

end Surfaces.Red.LinearSystem
