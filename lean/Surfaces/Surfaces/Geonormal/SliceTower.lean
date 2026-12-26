/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.SurfacePoint
public import Surfaces.Eff.RegularPrincipalization
public import Surfaces.Eff.BlowupComparison
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import all Surfaces.Geonormal.BlowupPrincipalization

/-! # Resolving all primary slices from one regular resolution -/

public section
noncomputable section
namespace Surfaces.Geonormal.Taylor

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open TauCeti.IsLocalRing Surfaces.Eff

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] {T Z : Scheme.{u}}

/-- Properness sends each closed center to the closed point of the local base. -/
theorem tower_punctured_iso [IsNoetherian T] (p : T ⟶ Spec (.of R)) [IsProper p]
    {q : Z ⟶ T} (tower : BlowupTower q) :
    IsIso (q ∣_ p ⁻¹ᵁ puncturedSpectrum R) := by
  induction tower with
  | id => infer_instance
  | @step Y _ _ r rest y cl _ dim ih =>
    have := rest.modification
    let I := (Y.fromSpecResidueField y).ker
    have eq : (I.support : Set Y) = {y} :=
      (Y.fromSpecResidueField y).support_ker.trans (by
        rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
    have closed := (r ≫ p).isClosedMap _ cl
    rw [Set.image_singleton] at closed
    have atBase : IsLocalRing.closedPoint R = (r ≫ p) y :=
      (IsLocalRing.specializes_closedPoint _).mem_closed closed (Set.mem_singleton _)
    rw [morphismRestrict_comp]
    have iso : IsIso (I.blowupToBase ∣_ r ⁻¹ᵁ (p ⁻¹ᵁ puncturedSpectrum R)) := by
      apply I.isIso_blowupToBase_restrict_of_disjoint_support
      rw [eq]
      apply Set.disjoint_left.mpr
      rintro x hx (rfl : x = y)
      exact (mem_puncturedSpectrum_iff R _).mp hx atBase.symm
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ iso ih

/-- A single regular resolution of the local surface, independent of the slice. -/
structure ReferenceResolution (R : Type u) [CommRing R] [IsLocalRing R] where
  W : Scheme.{u}
  integral : IsIntegral W
  regular : IsRegular W
  p : W ⟶ Spec (.of R)
  proper : IsProper p
  punctured : IsIso (p ∣_ puncturedSpectrum R)

variable [IsNoetherianRing R] [IsDomain R] {J : Ideal R}

/-- The pullback becomes Cartier on a tower which is unchanged over the puncture. -/
theorem ReferenceResolution.principalize (M : ReferenceResolution R)
    (dim : ringKrullDim R = 2) (rad : J.radical = IsLocalRing.maximalIdeal R) :
    ∃ (W : Scheme.{u}) (_ : IsIntegral W) (_ : IsNormalScheme W) (q : W ⟶ M.W),
      BlowupTower q ∧ IsIso ((q ≫ M.p) ∣_ puncturedSpectrum R) ∧
        ((sliceCenter J).comap (q ≫ M.p)).IsEffectiveCartier := by
  have := M.integral
  have := M.regular
  have := M.proper
  have := M.punctured
  have := isNoetherian_of_finiteType M.p
  have nonempty : Nonempty (puncturedSpectrum R) :=
    (nonempty_puncturedSpectrum_iff R).mpr (by rw [dim]; norm_num)
  obtain ⟨s, hs, sec⟩ := punctured_section M.p
  have d := dim_of_open_section _ _ s sec dim
  obtain ⟨W, int, norm, q, tower, pr⟩ :=
    QuadraticTransform.regular_principalize ((sliceCenter J).comap M.p) d.le
  have := tower.modification
  have := isNoetherian_of_finiteType q
  have iso : IsIso ((q ≫ M.p) ∣_ puncturedSpectrum R) := by
    rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (tower_punctured_iso M.p tower) M.punctured
  refine ⟨W, int, norm, q, tower, iso, QuadraticTransform.cartier_of_principal _ ?_ ?_⟩
  · obtain ⟨t, ht, fac⟩ := punctured_section (q ≫ M.p)
    obtain ⟨x⟩ := nonempty
    intro h
    have hit := (genericPoint_specializes (t x)).mem_closed
      ((sliceCenter J).comap (q ≫ M.p)).support.isClosed h
    rw [Scheme.IdealSheafData.support_comap] at hit
    change (t ≫ q ≫ M.p) x ∈ ((sliceCenter J).support : Set (Spec (.of R))) at hit
    rw [fac, sliceCenter_support rad] at hit
    exact (mem_puncturedSpectrum_iff R _).mp x.property hit
  · rw [Scheme.IdealSheafData.comap_comp]
    exact pr


variable {K : Type u} [Field K] [Algebra K R] {g : ℕ}

/-- The genus input is needed only on the reference resolution. -/
def ReferenceResolution.HasGenus (M : ReferenceResolution R) (K : Type u) [Field K]
    [Algebra K R] (g : ℕ) : Prop :=
  let _ : M.W.Over (Spec (.of K)) := ⟨M.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K R))⟩
  Module.Finite K (Cohomology (unit M.W) 1) ∧ Module.finrank K (Cohomology (unit M.W) 1) = g

/-- Factor the principalizing tower through the slice blowup and transfer H¹. -/
theorem ReferenceResolution.model (M : ReferenceResolution R) (dim : ringKrullDim R = 2)
    (rad : J.radical = IsLocalRing.maximalIdeal R) (genus : M.HasGenus K g) :
    Nonempty (BlowupModel K J g) := by
  have := M.proper
  have := isNoetherian_of_finiteType M.p
  obtain ⟨W, int, norm, q, tower, iso, eff⟩ := M.principalize dim rad
  have := tower.modification
  let f := (sliceCenter J).blowupLift (q ≫ M.p) eff
  have fac : f ≫ (sliceCenter J).blowupToBase = q ≫ M.p :=
    (sliceCenter J).blowupLift_blowupToBase _ eff
  have : IsProper (f ≫ (sliceCenter J).blowupToBase) := by rw [fac]; infer_instance
  have proper := IsProper.of_comp f (sliceCenter J).blowupToBase
  have nonempty : Nonempty (puncturedSpectrum R) :=
    (nonempty_puncturedSpectrum_iff R).mpr (by rw [dim]; norm_num)
  obtain ⟨s, hs, sec⟩ := punctured_section (q ≫ M.p)
  have d := dim_of_open_section _ _ s sec dim
  let _ : M.W.Over (Spec (.of K)) := ⟨M.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K R))⟩
  let over : W.Over (Spec (.of K)) := ⟨q ≫ M.W ↘ Spec (.of K)⟩
  obtain ⟨e⟩ := tower.h1Equiv K
  have := genus.1
  refine ⟨⟨W, over, int, norm, d.le, f, proper, ?_, s, inferInstance, ?_,
    Module.Finite.equiv e, e.finrank_eq.symm.trans genus.2⟩⟩
  · rw [fac, Category.assoc]
    rfl
  · rw [fac, sec]

/-- A single reference resolution supplies the models for every primary slice. -/
theorem ReferenceResolution.models (M : ReferenceResolution R) {c n : ℕ}
    (dim : ringKrullDim R = 2) (genus : M.HasGenus K g) :
    SurfaceBlowupModels K R c n g :=
  fun _ rad ↦ M.model dim rad genus

variable (K) {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [LocallyOfFiniteType (X ↘ Spec (.of K))] {x : X}

open IsLocalRing in
/-- Theorem 8.3 conditional on one presentation and one reference resolution. -/
theorem genus_of_reference_resolution [IsNormalScheme X] [IsAlgClosed K] [IsIntegral X]
    {p g : ℕ} [CharP K p]
    (large : 7 ≤ p) (dim : topologicalKrullDim X = 2)
    (closed : IsClosed ({x} : Set X)) (sing : ¬ IsRegularLocalRing (X.presheaf.stalk x))
    (D : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x))
    {t : X.presheaf.stalk x} (ht : t ∈ maximalIdeal _) (hit : D t = 1)
    (ci : OnePresentation K (X.presheaf.stalk x)
      ((maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2))
    (M : ReferenceResolution (X.presheaf.stalk x)) (genus : M.HasGenus K g) :
    HasTypeACompletion K (X.presheaf.stalk x) ∨ p / 6 ≤ g := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  exact genus_of_blowup_models K large dim closed sing D ht hit ci
    (M.models (surface_stalk_dim K dim closed) genus)

end Surfaces.Geonormal.Taylor
