/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalFinite
public import Surfaces.Red.Duality.Cover
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TopDual
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

/-! # Canonical existence from finite projections to the projective plane -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open Surfaces.Red Surfaces.Eff.FiniteDuality

namespace Surfaces.Eff.CanonicalExistence

universe u

variable (k : Type u) [Field k]

abbrev Index := ULift.{u} (Fin 3)

abbrev grading := Coordinates.grading k Index.{u}

abbrev plane := Proj (grading k)

abbrev omega := Proj.twistingSheaf (grading k) (-3)

def coord (i : Index.{u}) := SymmetricAlgebra.ι k (Index.{u} → k) (Pi.basisFun k Index.{u} i)

theorem degree (i : Index.{u}) : coord k i ∈ grading k 1 :=
  TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k _ _

abbrev patch (i : Index.{u}) : (plane k).Opens := Proj.basicOpen (grading k) (coord k i)

theorem affine (i : Index.{u}) : IsAffineOpen (patch k i) :=
  Proj.isAffineOpen_basicOpen _ _ (degree k i) (by decide)

theorem covers : ⨆ i, patch k i = ⊤ :=
  TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k _ (Pi.basisFun k Index.{u})
    (Pi.basisFun k Index.{u}).span_eq

def atlas : Cover (plane k) where
  I := Index.{u}
  U i := patch k i
  covers := covers k
  aff i := affine k i
  overlap i j := (affine k i).inf (affine k j)

def frame (i : Index.{u}) :
    Γ(plane k, patch k i) ≃ₗ[Γ(plane k, patch k i)] Γ(omega k, patch k i) :=
  Proj.twistingSheaf.chartSectionsLinearEquiv (-3) _ (degree k i) _ le_rfl

/-- A trace candidate exists over every field. Its representing property is CE3. -/
theorem plane_top : Nonempty (Cohomology (omega k) 2 ≃ₗ[k] k) := by
  simpa only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.reduceAdd,
    show (1 : ℤ) + 2 = 3 by decide] using
    (Pi.basisFun k Index.{u}).nonempty_linearEquiv_cohomology_top_twistingSheaf_neg_card
      (n := 1) (by simp)

theorem plane_twists (j : ℕ) :
    Nonempty (Cohomology (Proj.twistingSheaf (grading k) (-3 - (j : ℤ))) 2 ≃ₗ[k]
      Module.Dual k (grading k j)) :=
  (Pi.basisFun k Index.{u}).nonempty_linearEquiv_cohomology_top_twistingSheaf_dual
    _ (n := 1) (by simp) (by simp)

/-- CE2 allows arbitrary degrees, including over finite fields. -/
def Projections : Prop :=
  ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of k))], RegularSurface k Y →
    ∃ f : Y ⟶ plane k, f.IsOver (Spec (.of k)) ∧ IsFinite f

/-- CE5 on the three actual coordinate rings of a finite projection. -/
def ProjectionDuals : Prop :=
  ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of k))], RegularSurface k Y →
    ∀ (f : Y ⟶ plane k) [f.IsOver (Spec (.of k))] [IsFinite f] (i : Index.{u}),
      DualLine Γ(plane k, patch k i) Γ(Y, f ⁻¹ᵁ patch k i) (f.app (patch k i)).hom

variable {k}

theorem projection_iff (trace : DualizingAt k (plane k) 2 (omega k))
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (h : RegularSurface k Y)
    (f : Y ⟶ plane k) [f.IsOver (Spec (.of k))] [IsFinite f] :
    (∃ L : InvertibleSheaf Y, IsCanonical k Y L) ↔
      ∀ i : Index.{u}, DualLine Γ(plane k, patch k i) Γ(Y, f ⁻¹ᵁ patch k i)
        (f.app (patch k i)).hom := by
  have := h.proper
  have := Scheme.IsSeparated.of_isSeparated (Y ↘ Spec (.of k))
  have : SheafOfModules.isInvertible (plane k) (omega k) := inferInstance
  rw [canonical_iff f (omega k) (atlas k) trace]
  have eq (i : Index.{u}) := dualLine_iff (A := Γ(plane k, patch k i))
    (B := Γ(Y, f ⁻¹ᵁ patch k i)) (f.app (patch k i)).hom
    ((sectionsFunctor (patch k i)).obj (omega k)) (frame k i)
  exact ⟨fun a i ↦ (eq i).mpr (a i), fun a i ↦ (eq i).mp (a i)⟩

theorem canonicalExists_iff (proj : Projections k)
    (trace : DualizingAt k (plane k) 2 (omega k)) :
    CanonicalExists k ↔ ProjectionDuals k := by
  constructor
  · intro can Y _ h f _ _
    exact (projection_iff trace h f).mp (can h)
  · intro localDual Y _ h
    obtain ⟨f, over, fin⟩ := proj h
    exact (projection_iff trace h f).mpr (localDual h f)

theorem geometry_iff (proj : Projections k) (trace : DualizingAt k (plane k) 2 (omega k)) :
    SurfaceGeometry k ↔ SurfaceResolution k ∧ ProjectionDuals k ∧ BoundedBlowdowns k := by
  rw [surfaceGeometry_iff_three, canonicalExists_iff proj trace]

end Surfaces.Eff.CanonicalExistence
