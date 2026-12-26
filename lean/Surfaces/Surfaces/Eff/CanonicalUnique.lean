/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Representing

/-! # Uniqueness of the sheaf representing a cohomology dual

A trace on one representative determines a unique morphism to the other.
Testing against the two representatives themselves proves that the maps
are inverse. Only finite presentation of those two objects is required.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {n : ℕ} {R S : X.Modules} [R.IsFinitePresentation] [S.IsFinitePresentation]

/-- For fixed representing traces the isomorphism preserving them is unique. -/
theorem trace_iso_unique (r : Cohomology R n →ₗ[k] k) (s : Cohomology S n →ₗ[k] k)
    (hr : ∀ M : X.Modules, M.IsFinitePresentation →
      Function.Bijective (fun b : M ⟶ R ↦ r.comp (cohomologyMapBaseLinear k X b n)))
    (hs : ∀ M : X.Modules, M.IsFinitePresentation →
      Function.Bijective (fun b : M ⟶ S ↦ s.comp (cohomologyMapBaseLinear k X b n))) :
    ∃! e : R ≅ S, s.comp (cohomologyMapBaseLinear k X e.hom n) = r := by
  obtain ⟨f, hf⟩ := (hs R inferInstance).surjective r
  obtain ⟨g, hg⟩ := (hr S inferInstance).surjective s
  change s.comp (cohomologyMapBaseLinear k X f n) = r at hf
  change r.comp (cohomologyMapBaseLinear k X g n) = s at hg
  have fg : f ≫ g = 𝟙 R := by
    apply (hr R inferInstance).injective
    simp only [cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc, hg, hf,
      cohomologyMapBaseLinear_id, LinearMap.comp_id]
  have gf : g ≫ f = 𝟙 S := by
    apply (hs S inferInstance).injective
    simp only [cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc, hf, hg,
      cohomologyMapBaseLinear_id, LinearMap.comp_id]
  refine ⟨⟨f, g, fg, gf⟩, hf, fun e he ↦ Iso.ext ?_⟩
  exact (hs R inferInstance).injective (he.trans hf.symm)

/-- The representing object is unique up to isomorphism even when the traces are hidden. -/
theorem trace_unique (h : TraceDuality k X n R) (h' : TraceDuality k X n S) :
    Nonempty (R ≅ S) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := h'
  exact ⟨(trace_iso_unique r s hr hs).exists.choose⟩

/-- Canonical line bundles have the same class, without regularity assumptions on X. -/
theorem canonical_unique {ω η : InvertibleSheaf X} (h : IsCanonical k X ω)
    (h' : IsCanonical k X η) : LineBundleClass.mk ω = LineBundleClass.mk η :=
  LineBundleClass.mk_eq_mk_iff.mpr (trace_unique (k := k) (n := 2) h h')

end Surfaces.Eff
