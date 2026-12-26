/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MVDescent
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # A bijectivity criterion for the map induced on two quotients -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


open scoped TensorProduct

theorem tensor_bijective {k : Type u} [Field k]
    {S T J V W H : Type u} [AddCommGroup S] [AddCommGroup T] [AddCommGroup J]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup H] [Module k V] [Module k W]
    (f : S →+ V) (g : T →+ W) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (b : J →+ H) (hb : Function.Surjective b)
    (F : J →+ (V ⊗[k] W)) (ker : ∀ x, b x = 0 → F x = 0)
    (d : (V ⊗[k] W) →+ H) (hd : ∀ x, d (F x) = b x)
    (gen : ∀ x y, ∃ z, F z = f x ⊗ₜ[k] g y) : Function.Bijective d := by
  have onto : Function.Surjective F := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨s, rfl⟩ := hf x
      obtain ⟨t, rfl⟩ := hg y
      exact gen s t
    | add _ _ hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
  constructor
  · apply (injective_iff_map_eq_zero d).mpr
    intro z hz
    obtain ⟨x, rfl⟩ := onto z
    exact ker x ((hd x).symm.trans hz)
  · intro z
    obtain ⟨x, rfl⟩ := hb z
    exact ⟨F x, hd x⟩

end Surfaces.Eff.ProductTrace
