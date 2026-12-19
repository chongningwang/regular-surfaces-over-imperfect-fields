/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Constants
public import Surfaces.Eff.Albanese
public import Surfaces.Eff.Geometric

/-! # Examples with prescribed canonical order over a specified ground field

The presentation of the constant field can change along any field
isomorphism. This keeps the order-five example over the requested
rational function field itself.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

/-- A geometrically nonnormal regular surface in case C with exact order `n`. -/
@[expose] def ExampleC (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of k))) (ω : InvertibleSheaf X),
    RegularSurface k X ∧ IsCanonical k X ω ∧ NumTrivial k X (mk ω) ∧
    ¬ GeomNormal k X ∧ TrivialAlbanese k X ∧ orderOf (mk ω) = n

variable {k K : Type u} [Field k] [Field K] {n : ℕ}

theorem ExampleC.of_powers {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {ω : InvertibleSheaf X} (h : RegularSurface k X) (can : IsCanonical k X ω)
    (nn : ¬ GeomNormal k X) (alb : TrivialAlbanese k X) (pos : 0 < n)
    (powers : ∀ m : ℕ, mk ω ^ m = 1 ↔ n ∣ m) : ExampleC k n := by
  have := h.proper
  have eq := (powers n).mpr dvd_rfl
  exact ⟨X, inferInstance, ω, h, can, torsion_numTrivial pos eq, nn, alb,
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one eq) ((powers _).mp (pow_orderOf_eq_one _))⟩

theorem ExampleC.transport (e : k ≃+* K) (a : ExampleC k n) : ExampleC K n := by
  obtain ⟨X, o, ω, h, can, num, nn, alb, ord⟩ := a
  let _ : Algebra k K := e.toRingHom.toAlgebra
  have : FiniteDimensional k K :=
    FiniteDimensional.of_surjective (Algebra.linearMap k K) e.surjective
  have : IsIso (CommRingCat.ofHom (algebraMap k K)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  let f := Spec.algebraMap k K
  have : IsIso f := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  let _ : X.Over (Spec (.of K)) := ⟨(X ↘ Spec (.of k)) ≫ inv f⟩
  have comp : (X ↘ Spec (.of K)) ≫ Spec.algebraMap k K = X ↘ Spec (.of k) :=
    by change ((X ↘ Spec (.of k)) ≫ inv f) ≫ f = _; simp
  have := h.integral
  have := h.proper
  have := iso_of_exact h.constants
  have c : Function.Bijective (baseRingToGlobalSections K X) := by
    apply exact_of_iso
    change IsIso (((X ↘ Spec (.of k)) ≫ inv f).appTop)
    rw [Scheme.Hom.comp_appTop]
    have : IsIso (inv f).appTop := inferInstanceAs (IsIso ((inv f).app ⊤))
    infer_instance
  refine ⟨X, inferInstance, ω, ⟨h.integral, h.dimension, h.regular, ?_, h.ample, c⟩,
    canonical_over_constants comp can, numTrivial_over_constants comp num, ?_,
    alb.descend c (𝟙 X) (inv f) (Category.id_comp _), ord⟩
  · exact inferInstanceAs (IsProper ((X ↘ Spec (.of k)) ≫ inv f))
  · intro h'
    apply nn
    unfold GeomNormal
    rw [← comp]
    exact ((geometrically IsNormalScheme).cancel_right_of_respectsIso _ f).mpr h'

end Surfaces.Eff
