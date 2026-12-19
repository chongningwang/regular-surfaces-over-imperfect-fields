/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CuspProduct
public import Surfaces.Eff.AffineLine

/-! # Joining geometric points of affine schemes by polynomial paths
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial
open scoped TensorProduct

noncomputable section

variable {k R S : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Any two geometric points over the same algebraically closed field
are the endpoints of a map from the affine line. -/
@[expose] def PolynomialPaths (k R : Type u) [Field k] [CommRing R] [Algebra k R] : Prop :=
  ∀ {F : Type u} [Field F] [Algebra k F] [IsAlgClosed F] (a b : R →ₐ[k] F),
    ∃ h : R →ₐ[k] F[X], ∀ x, eval 0 (h x) = a x ∧ eval 1 (h x) = b x

namespace PolynomialPaths

open Algebra.TensorProduct

theorem tensor (h : PolynomialPaths k R) (g : PolynomialPaths k S) :
    PolynomialPaths k (R ⊗[k] S) := by
  intro F _ _ _ a b
  obtain ⟨u, hu⟩ := h (a.comp includeLeft) (b.comp includeLeft)
  obtain ⟨v, hv⟩ := g (a.comp includeRight) (b.comp includeRight)
  refine ⟨productMap u v, fun x ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx.1, hx.2, hy.1, hy.2]
  | tmul r s =>
    rw [show r ⊗ₜ[k] s = (includeLeft (S := k) r : R ⊗[k] S) * includeRight s by simp]
    simp only [map_mul, eval_mul]
    have left (r : R) : productMap u v (includeLeft (S := k) r) = u r := by simp
    have right (s : S) : productMap u v (includeRight s) = v s := by simp
    rw [left, right, (hu r).1, (hu r).2, (hv s).1, (hv s).2]
    exact ⟨rfl, rfl⟩

variable {F : Type u} [Field F] [Algebra k F]

/-- The endpoint identities as algebra homomorphisms. -/
theorem join [IsAlgClosed F] (h : PolynomialPaths k R) (a b : R →ₐ[k] F) :
    ∃ g : R →ₐ[k] F[X],
      ((aeval (0 : F)).restrictScalars k).comp g = a ∧
      ((aeval (1 : F)).restrictScalars k).comp g = b := by
  obtain ⟨g, e⟩ := h a b
  exact ⟨g, AlgHom.ext fun x ↦ (e x).1,
    AlgHom.ext fun x ↦ (e x).2⟩

end PolynomialPaths

end

end Surfaces.Eff
