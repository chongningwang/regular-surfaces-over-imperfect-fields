/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteTrace
public import Surfaces.Eff.GeometryInputs
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic

/-! # Canonical existence via a finite morphism to a surface with a trace -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open Surfaces.Red Surfaces.Eff.FiniteDuality

namespace Surfaces.Eff.CanonicalExistence

universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] (W : X.Modules) (D : Cover X)

/-- On a chart with rings A → B the module is Hom_A(B, Γ(W)), with B acting
by multiplication on the argument. -/
def ChartLines : Prop :=
  ∀ i : D.I, Module.Invertible Γ(Y, f ⁻¹ᵁ D.U i)
    ((ModuleCat.coextendScalars (f.app (D.U i)).hom).obj ((sectionsFunctor (D.U i)).obj W))

private def charts : Y.OpenCover :=
  Scheme.Cover.mkOfCovers D.I (fun i ↦ Spec Γ(Y, f ⁻¹ᵁ D.U i))
    (fun i ↦ ((D.aff i).preimage f).fromSpec) (by
      intro y
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (show y ∈ ⨆ i, f ⁻¹ᵁ D.U i by rw [f.iSup_preimage_eq_top D.covers]; trivial)
      refine ⟨i, ?_⟩
      change y ∈ ((D.aff i).preimage f).fromSpec.opensRange
      rwa [IsAffineOpen.opensRange_fromSpec])

/-- The ring-theoretic test on a trivializing open of the target. -/
def DualLine (A B : Type u) [CommRing A] [CommRing B] (j : A →+* B) : Prop :=
  let := j.toAlgebra
  let := Coextension.action A B A
  Module.Invertible B (B →ₗ[A] A)

theorem dualLine_iff {A B : CommRingCat.{u}} (j : A →+* B)
    (N : ModuleCat.{u} A) (e : A ≃ₗ[A] N) :
    DualLine A B j ↔ Module.Invertible B ((ModuleCat.coextendScalars j).obj N) := by
  let := j.toAlgebra
  let := Coextension.action A B A
  let i : ModuleCat.of A A ≅ N := e.toModuleIso
  let a := (Coextension.moduleCatEquiv A B A).trans
    ((ModuleCat.coextendScalars j).mapIso i).toLinearEquiv
  constructor
  · intro h
    have : Module.Invertible B (B →ₗ[A] A) := h
    exact Module.Invertible.congr a
  · intro h
    exact Module.Invertible.congr a.symm

variable [IsLocallyNoetherian X] [QuasiSeparatedSpace Y] [W.IsFinitePresentation]

theorem invertible_iff :
    SheafOfModules.isInvertible Y (dual f W D) ↔ ChartLines f W D := by
  have : (algebraSheaf f).IsFinitePresentation :=
    isFinitePresentation_pushforward_of_isFinite f (𝟙_ Y.Modules)
  rw [SheafOfModules.isInvertible_iff_forall_restrict (charts f D)]
  constructor
  · intro h i
    apply (isInvertible_tilde_iff _).mp
    exact (SheafOfModules.isInvertible _).prop_of_iso (chartEquiv W f D i) (h i)
  · intro h i
    exact (SheafOfModules.isInvertible _).prop_of_iso (chartEquiv W f D i).symm
      ((isInvertible_tilde_iff _).mpr (h i))

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [f.IsOver (Spec (.of k))]

/-- The trace transfers along any finite map. Invertibility is the only
remaining condition, and uniqueness makes the affine test necessary too. -/
theorem canonical_iff (t : DualizingAt k X 2 W) :
    (∃ L : InvertibleSheaf Y, IsCanonical k Y L) ↔ ChartLines f W D := by
  have := dual_fp f W D
  have h := dualizing f D t
  rw [← invertible_iff]
  constructor
  · rintro ⟨L, can⟩
    obtain ⟨e⟩ := trace_unique (k := k) (n := 2) (R := L.obj) (S := dual f W D) can h
    exact (SheafOfModules.isInvertible Y).prop_of_iso e L.property
  · exact fun inv ↦ ⟨⟨_, inv⟩, h⟩

end Surfaces.Eff.CanonicalExistence
