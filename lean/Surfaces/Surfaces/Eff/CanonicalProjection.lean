/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalPlane
public import Surfaces.Eff.ProjectionSections

/-! # Finite projections to the projective plane over arbitrary fields -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Surfaces.Red TauCeti.SymmetricAlgebra

namespace Surfaces.Eff.CanonicalExistence

universe u

variable (k : Type u) [Field k]

/-- CE2. Three homogeneous forms give a finite map without extending the field. -/
theorem projections : Projections k := by
  intro Y _ h
  obtain ⟨J, fin, g, _, hg⟩ := Coordinates.finite_map h
  obtain ⟨P, s, cov, aff⟩ := three_sections g h
  obtain ⟨R⟩ := Coordinates.ratios P (fun i : Index.{u} ↦ s i.down)
  obtain ⟨f, over, affine⟩ := R.to_space (k := k)
    (by simpa only [iSup_ulift] using cov) (fun i ↦ aff i.down)
  have : IsProper (Coordinates.space k Index.{u} ↘ Spec (.of k)) := by
    rw [over_eq_projToSpec]
    infer_instance
  have : IsProper (f ≫ Coordinates.space k Index.{u} ↘ Spec (.of k)) := by
    rw [HomIsOver.comp_over]
    exact h.proper
  exact ⟨f, over, IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨IsProper.of_comp f (Coordinates.space k Index.{u} ↘ Spec (.of k)), affine⟩⟩

theorem canonical_iff_duals (trace : DualizingAt k (plane k) 2 (omega k)) :
    CanonicalExists k ↔ ProjectionDuals k :=
  canonicalExists_iff (projections k) trace

theorem geometry_iff_duals (trace : DualizingAt k (plane k) 2 (omega k)) :
    SurfaceGeometry k ↔ SurfaceResolution k ∧ ProjectionDuals k ∧ BoundedBlowdowns k :=
  geometry_iff (projections k) trace

end Surfaces.Eff.CanonicalExistence
