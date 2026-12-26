/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.SliceTower
import all Surfaces.Geonormal.SliceTower
import Surfaces.Eff.SteinModification
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Cohomology.Localization
import TauCeti.AlgebraicGeometry.Restrict
import all Surfaces.Eff.BlowupComparison

/-! # Finiteness of first cohomology on a local resolution -/

public section
noncomputable section
namespace Surfaces.Geonormal.Taylor

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open TauCeti.IsLocalRing Surfaces.Eff Surfaces.Red IsLocalRing

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Inject first cohomology into that of a projective cover by the contraction edge map. -/
theorem ReferenceResolution.finite_over_base (M : ReferenceResolution R) :
    let _ : M.W.Over (Spec (.of R)) := ⟨M.p⟩
    Module.Finite R (Cohomology (unit M.W) 1) := by
  intro over
  have := M.integral
  have := M.regular
  have := M.proper
  obtain ⟨Z, _, q, _, -, _, eq⟩ := Stein.projective_cover M.p
  have : q.IsOver (Spec (.of R)) := ⟨eq.symm⟩
  have := finite_cohomology_of_isProjectiveOver R (unit Z) 1
  let e := cohomologyBaseLinearEquivOfIso R (contractionUnitIso q) 1
  exact Module.Finite.of_injective
    ((ProperExcision.edgeLinear R q (unit Z) 1).comp e.toLinearMap)
    ((ProperExcision.edge_one q _).comp e.injective)

omit [IsNoetherianRing R] in
/-- Over a principal open in the puncture the resolution is affine. -/
theorem ReferenceResolution.affine_basic (M : ReferenceResolution R) {r : R}
    (hr : r ∈ maximalIdeal R) :
    let _ : M.W.Over (Spec (.of R)) := ⟨M.p⟩
    IsAffineOpen (M.W.basicOpen (baseRingToGlobalSections R M.W r)) := by
  intro over
  let a := (Scheme.ΓSpecIso (.of R)).inv r
  let U := (Spec (.of R)).basicOpen a
  have sub : U ≤ puncturedSpectrum R := by
    intro x hx
    apply (mem_puncturedSpectrum_iff R x).mpr
    intro e
    subst x
    change closedPoint R ∈ (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r) at hx
    rw [basicOpen_eq_of_affine] at hx
    exact hx hr
  have iso : IsIso (M.p ∣_ U) :=
    IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) M.punctured sub
  have : IsAffine U.toScheme := (isAffineOpen_top _).basicOpen a
  rw [baseRingToGlobalSections_apply]
  change IsAffineOpen (M.W.basicOpen (M.p.app ⊤ a))
  rw [← Scheme.preimage_basicOpen]
  exact IsAffine.of_isIso (M.p ∣_ U)

/-- Every class vanishes after multiplication by a power of each nonunit. -/
theorem ReferenceResolution.torsion (M : ReferenceResolution R) :
    let _ : M.W.Over (Spec (.of R)) := ⟨M.p⟩
    ∀ (x : Cohomology (unit M.W) 1) (r : R), r ∈ maximalIdeal R → ∃ n : ℕ, r ^ n • x = 0 := by
  intro over x r hr
  have := M.proper
  have := isNoetherian_of_finiteType M.p
  let a := baseRingToGlobalSections R M.W r
  have loc := isLocalizedModule_cohomologyOnResLinear_comp_cohomologyOnTopLinearEquiv_symm
    (unit M.W) a 1
  have van := subsingleton_cohomologyOn_succ_of_isAffineOpen (unit M.W) (M.affine_basic hr) 0
  obtain ⟨s, ⟨n, rfl⟩, hs⟩ := (IsLocalizedModule.subsingleton_iff (Submonoid.powers a)
    (cohomologyOnResLinear (unit M.W) 1 (le_top : M.W.basicOpen a ≤ ⊤) ∘ₗ
      (cohomologyOnTopLinearEquiv (unit M.W) 1).symm.toLinearMap)).mp van x
  refine ⟨n, ?_⟩
  rw [base_smul_cohomology, map_pow]
  exact hs


section Algebra

variable {K : Type u} [Field K] [Algebra K R]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower K R V]
  [Module.Finite R V]

/-- Descend the maximal ideal filtration, lifting coefficients from the residue field. -/
private theorem fg_of_power (lift : ∀ r : R, ∃ c : K, r - algebraMap K R c ∈ maximalIdeal R)
    (N : Submodule R V) (n : ℕ) (zero : maximalIdeal R ^ n • N = ⊥) :
    (N.restrictScalars K).FG := by
  induction n generalizing N with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at zero
    simp [zero, Submodule.fg_bot]
  | succ n ih =>
    rw [pow_succ, Submodule.mul_smul] at zero
    have next := ih _ zero
    obtain ⟨s, fin, eq⟩ := Submodule.fg_def.mp (_root_.IsNoetherian.noetherian N)
    apply ((Submodule.fg_span (R := K) fin).sup next).of_le
    intro x hx
    have mem : x ∈ Submodule.span R s := eq.symm ▸ (show x ∈ N from hx)
    clear hx
    induction mem using Submodule.span_induction with
    | mem x h => exact Submodule.mem_sup_left (Submodule.subset_span h)
    | zero => exact zero_mem _
    | add x y _ _ a b => exact add_mem a b
    | smul r x hx h =>
      obtain ⟨c, hc⟩ := lift r
      rw [show r • x = c • x + (r - algebraMap K R c) • x by
        rw [sub_smul, IsScalarTower.algebraMap_smul, add_sub_cancel]]
      rw [eq] at hx
      have mem : (r - algebraMap K R c) • x ∈ maximalIdeal R • N :=
        Submodule.smul_mem_smul hc hx
      exact add_mem (Submodule.smul_mem _ c h) (Submodule.mem_sup_right mem)

/-- A finite module supported at a rational closed point is finite over the ground field. -/
theorem finite_of_local_torsion
    (lift : ∀ r : R, ∃ c : K, r - algebraMap K R c ∈ maximalIdeal R)
    (tor : ∀ (x : V) (r : R), r ∈ maximalIdeal R → ∃ n : ℕ, r ^ n • x = 0) :
    Module.Finite K V := by
  have fg : ∀ N : Submodule R V, N.FG → (N.restrictScalars K).FG := by
    intro N h
    induction N, h using Submodule.fg_induction with
    | singleton x =>
      have le : maximalIdeal R ≤ (Submodule.span R {x}).annihilator.radical := by
        intro r hr
        obtain ⟨n, hn⟩ := tor x r hr
        exact ⟨n, (Submodule.mem_annihilator_span_singleton x _).mpr hn⟩
      obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg le
        (maximalIdeal R).fg_of_isNoetherianRing
      exact fg_of_power lift _ n (Submodule.le_annihilator_iff.mp hn)
    | sup _ _ _ _ a b =>
      rw [Submodule.restrictScalars_sup]
      exact a.sup b
  exact ⟨by simpa using fg ⊤ Module.Finite.fg_top⟩

end Algebra

/-- First cohomology of a resolution over a rational closed point is finite-dimensional. -/
theorem ReferenceResolution.finite (M : ReferenceResolution R) (K : Type u) [Field K]
    [Algebra K R] (lift : ∀ r : R, ∃ c : K, r - algebraMap K R c ∈ maximalIdeal R) :
    let _ : M.W.Over (Spec (.of K)) := ⟨M.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K R))⟩
    Module.Finite K (Cohomology (unit M.W) 1) := by
  intro over
  let _ : M.W.Over (Spec (.of R)) := ⟨M.p⟩
  have base : M.W ↘ Spec (.of R) ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      M.W ↘ Spec (.of K) := rfl
  have := isScalarTower_cohomology_of_comp_eq base (unit M.W) 1
  have fin : Module.Finite R (Cohomology (unit M.W) 1) := M.finite_over_base
  exact finite_of_local_torsion lift M.torsion

/-- The first cohomology dimension on this particular resolution. -/
def ReferenceResolution.h1Dim (M : ReferenceResolution R) (K : Type u) [Field K]
    [Algebra K R] : ℕ :=
  let _ : M.W.Over (Spec (.of K)) := ⟨M.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K R))⟩
  Module.finrank K (Cohomology (unit M.W) 1)

variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [LocallyOfFiniteType (X ↘ Spec (.of K))] {x : X}

/-- The local dichotomy for every reference resolution, with no cohomological input. -/
theorem genus_on_resolution [IsNormalScheme X] [IsAlgClosed K] [IsIntegral X]
    {p : ℕ} [CharP K p]
    (large : 7 ≤ p) (dim : topologicalKrullDim X = 2)
    (closed : IsClosed ({x} : Set X)) (sing : ¬ IsRegularLocalRing (X.presheaf.stalk x))
    (D : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x))
    {t : X.presheaf.stalk x} (ht : t ∈ maximalIdeal _) (hit : D t = 1)
    (ci : OnePresentation K (X.presheaf.stalk x)
      ((maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2))
    (M : ReferenceResolution (X.presheaf.stalk x)) :
    HasTypeACompletion K (X.presheaf.stalk x) ∨ p / 6 ≤ M.h1Dim K := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  exact genus_of_reference_resolution K large dim closed sing D ht hit ci M
    ⟨M.finite K (closed_residue_lift K closed), rfl⟩

end Surfaces.Geonormal.Taylor
