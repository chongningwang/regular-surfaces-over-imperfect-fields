/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Global
public import Surfaces.Eff.Statements

/-! # Top-degree trace pairings and finite adjunction in any degree -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Canonical Scheme.Modules MonoidalCategory

/-- Duality in degree n with a single trace, evaluated on coherent sheaves. -/
@[expose] def DualizingAt (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (n : ℕ) (R : X.Modules) : Prop :=
  ∃ tr : Cohomology R n →ₗ[k] k, ∀ M : X.Modules, M.IsFinitePresentation →
    Function.Bijective (fun b : M ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b n))

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] {n : ℕ}

theorem DualizingAt.iso {R S : Y.Modules} (h : DualizingAt k Y n R) (e : S ≅ R) :
    DualizingAt k Y n S := by
  obtain ⟨tr, ht⟩ := h
  refine ⟨tr.comp (cohomologyMapBaseLinear k Y e.hom n), fun M fin ↦ ?_⟩
  have bij := (ht M fin).comp (Iso.homCongr (Iso.refl M) e).bijective
  simpa only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    cohomologyMapBaseLinear_comp, LinearMap.comp_assoc] using bij

theorem DualizingAt.adjunction (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsFinite f]
    [IsNoetherian X] (homeo : IsHomeomorph f) {W : X.Modules} (can : DualizingAt k X n W)
    {R : Y.Modules} (t : (pushforward f).obj R ⟶ W)
    (bij : ∀ M, Function.Bijective (fun b : M ⟶ R ↦ (pushforward f).map b ≫ t)) :
    DualizingAt k Y n R := by
  obtain ⟨tr, ht⟩ := can
  let E (M : Y.Modules) :=
    f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage k M (acyclic f homeo M) n
  let trace := (tr.comp (cohomologyMapBaseLinear k X t n)).comp (E R).symm.toLinearMap
  refine ⟨trace, fun M fin ↦ ?_⟩
  have h := (E M).symm.dualMap.bijective.comp
    ((ht ((pushforward f).obj M) inferInstance).comp (bij M))
  have transfer {A B : Type u} {g h : A → B} (hg : Function.Bijective g)
      (eq : ∀ a, g a = h a) : Function.Bijective h := funext eq ▸ hg
  refine transfer h (fun b ↦ ?_)
  ext x
  have nat : E R (cohomologyMapBaseLinear k X ((pushforward f).map b) n ((E M).symm x)) =
      cohomologyMapBaseLinear k Y b n (E M ((E M).symm x)) :=
    f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage_naturality k b
      (acyclic f homeo M) (acyclic f homeo R) n _
  rw [LinearEquiv.apply_symm_apply] at nat
  change tr (cohomologyMapBaseLinear k X ((pushforward f).map b ≫ t) n ((E M).symm x)) =
    tr (cohomologyMapBaseLinear k X t n ((E R).symm (cohomologyMapBaseLinear k Y b n x)))
  rw [cohomologyMapBaseLinear_comp, LinearMap.comp_apply, ← nat, LinearEquiv.symm_apply_apply]

end Surfaces.Eff
