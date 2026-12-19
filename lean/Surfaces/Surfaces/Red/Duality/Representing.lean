/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Statements

/-! # A trace representing the dual of cohomology in degree i -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Red

universe u

/-- One trace, natural in the finitely presented coefficient module. -/
@[expose] def TraceDuality (k : Type u) [Field k] (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
    (i : ℕ) (R : Y.Modules) : Prop :=
  ∃ tr : Cohomology R i →ₗ[k] k, ∀ M : Y.Modules, M.IsFinitePresentation →
    Function.Bijective (fun b : M ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k Y b i))

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {i : ℕ}

theorem TraceDuality.iso {R S : Y.Modules} (h : TraceDuality k Y i R) (e : S ≅ R) :
    TraceDuality k Y i S := by
  obtain ⟨tr, ht⟩ := h
  refine ⟨tr.comp (cohomologyMapBaseLinear k Y e.hom i), fun M fin ↦ ?_⟩
  have bij := (ht M fin).comp (Iso.homCongr (Iso.refl M) e).bijective
  simpa only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    cohomologyMapBaseLinear_comp, LinearMap.comp_assoc] using bij

end Surfaces.Red
