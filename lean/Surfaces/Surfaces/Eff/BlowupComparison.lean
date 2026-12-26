/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupCohomology
import all Surfaces.Eff.DirectImageEdge

/-! # Linear comparison of first cohomology under point blowups -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u
variable (K : Type u) [CommRing K] {X Y : Scheme.{u}}
  [Y.Over (Spec (.of K))]

section
variable [X.Over (Spec (.of K))]

/-- The direct image comparison is linear over the common affine base. -/
def ProperExcision.edgeLinear (f : X ⟶ Y) [f.IsOver (Spec (.of K))]
    (M : X.Modules) (n : ℕ) :
    Cohomology ((pushforward f).obj M) n →ₗ[K] Cohomology M n where
  __ := edge f M n
  map_smul' r x := by
    have h := congrArg Scheme.Hom.appTop (HomIsOver.comp_over (f := f) (S := Spec (.of K)))
    rw [Scheme.Hom.comp_appTop] at h
    change edge f M n (r • x) = r • edge f M n x
    rw [base_smul_cohomology, base_smul_cohomology]
    rw [edge, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      f.cohomologyPullback_smul, ← coe_cohomologyMapLinear, LinearMap.map_smul,
      baseRingToGlobalSections_apply, baseRingToGlobalSections_apply, ← h]
    rfl

/-- A contraction with locally vanishing first cohomology preserves the full
first cohomology module, including when it is nonzero. -/
def contractionH1Equiv (f : X ⟶ Y) [f.IsOver (Spec (.of K))] [IsContraction f]
    {ι : Type*} {B : ι → Y.Opens} (basis : TopologicalSpace.Opens.IsBasis (Set.range B))
    (van : ∀ i, Subsingleton (cohomologyOn (unit X) 1 (f ⁻¹ᵁ B i))) :
    Cohomology (unit Y) 1 ≃ₗ[K] Cohomology (unit X) 1 := by
  exact (cohomologyBaseLinearEquivOfIso K (contractionUnitIso f) 1).trans
    (LinearEquiv.ofBijective (ProperExcision.edgeLinear K f (unit X) 1)
      ⟨ProperExcision.edge_one f _, edge_one_surjective f _ basis van⟩)

end

/-- Blowing up a regular closed point of local dimension two preserves H¹.
The blowup carries the composite map to the given base. -/
def PointBlowup.h1Equiv [IsNoetherian Y] [IsIntegral Y] [IsNormalScheme Y]
    (y : Y) (cl : IsClosed {y}) [IsRegularLocalRing (Y.presheaf.stalk y)]
    (dim : ringKrullDim (Y.presheaf.stalk y) = 2) :
    let I := (Y.fromSpecResidueField y).ker
    let _ : I.blowup.Over (Spec (.of K)) := ⟨I.blowupToBase ≫ Y ↘ Spec (.of K)⟩
    Cohomology (unit Y) 1 ≃ₗ[K] Cohomology (unit I.blowup) 1 := by
  intro I over
  have : I.blowupToBase.IsOver (Spec (.of K)) := ⟨rfl⟩
  have := modification y cl dim
  have := reduced I
  have := (IsModification.birational I.blowupToBase).irreducibleSpace
  have := isIntegral_of_irreducibleSpace_of_isReduced I.blowup
  have := Modification.contraction I.blowupToBase
  exact contractionH1Equiv K I.blowupToBase (B := fun U : Y.affineOpens ↦ U.val)
    (by simpa using Y.isBasis_affineOpens)
    (fun U ↦ affine_preimage_h1 y cl dim U.property)

/-- Iterating the linear equivalence uses the base action induced by the full
composite. No vanishing or finite-dimensionality assumption on the base is needed. -/
theorem BlowupTower.h1Equiv [IsNoetherian Y] {r : X ⟶ Y} (t : BlowupTower r) :
    let _ : X.Over (Spec (.of K)) := ⟨r ≫ Y ↘ Spec (.of K)⟩
    Nonempty (Cohomology (unit Y) 1 ≃ₗ[K] Cohomology (unit X) 1) := by
  induction t with
  | id =>
    simp only
    exact ⟨LinearEquiv.refl _ _⟩
  | @step Z _ _ q rest z cl _ dim ih =>
    have := rest.modification
    have := isNoetherian_of_finiteType q
    let _ : Z.Over (Spec (.of K)) := ⟨q ≫ Y ↘ Spec (.of K)⟩
    obtain ⟨e⟩ := ih
    simp only
    exact ⟨e.trans (PointBlowup.h1Equiv K z cl dim)⟩

end Surfaces.Eff
