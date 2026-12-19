/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RetractionRing

/-! # Local and rational generators of the differential module

A free generator over a local ring differs by a unit from a single
differential. Over the generic point its dual spans the derivations.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open KaehlerDifferential

variable {k A F : Type u} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
  [Field F] [Algebra k F]

theorem differential_unit (s : Ω[A⁄k]) (ns : s ≠ 0)
    (span : ∀ w, ∃ a : A, a • s = w) :
    ∃ a u : A, IsUnit u ∧ D k A a = u • s := by
  by_contra no
  have small (w : Ω[A⁄k]) (h : w ∈ Submodule.span A (Set.range (D k A))) :
      ∃ a ∈ IsLocalRing.maximalIdeal A, a • s = w := by
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      obtain ⟨u, hu⟩ := span _
      exact ⟨u, fun inv ↦ no ⟨a, u, inv, hu.symm⟩, hu⟩
    | zero => exact ⟨0, zero_mem _, zero_smul _ _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, add_smul ..⟩
    | smul r x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨r * a, Ideal.mul_mem_left _ _ ha, mul_smul ..⟩
  obtain ⟨a, ha, eq⟩ := small s (by rw [span_range_derivation]; trivial)
  have unit := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits a ha
  exact ns ((unit.smul_eq_zero).mp (by rw [sub_smul, one_smul, eq, sub_self]))

theorem differential_coordinate (s : Ω[F⁄k]) (ns : s ≠ 0) (dim : Module.finrank F Ω[F⁄k] = 1) :
    ∃ δ : Derivation k F F, (∀ d : Derivation k F F, ∃ c : F, d = c • δ) ∧
      ∀ a b, D k F a = b • s → δ a = b := by
  let e : F ≃ₗ[F] Ω[F⁄k] := LinearEquiv.ofBijective (LinearMap.toSpanSingleton F _ s)
    ⟨fun a b eq ↦ smul_left_injective F ns eq, (finrank_eq_one_iff_of_ne_zero' s ns).mp dim⟩
  let δ := e.symm.toLinearMap.compDer (D k F)
  have co (x : F) : δ x • s = D k F x := e.apply_symm_apply _
  refine ⟨δ, fun d ↦ ⟨d.liftKaehlerDifferential s, ?_⟩,
    fun a b h ↦ smul_left_injective F ns ((co a).trans h)⟩
  ext x
  have eq := congrArg d.liftKaehlerDifferential (co x)
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, mul_comm] at eq
  exact eq.symm

end Surfaces.Eff
