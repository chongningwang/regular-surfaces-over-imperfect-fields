/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryClass

/-! # The Čech cokernel has dimension one
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial
open LaurentPolynomial (T invert trunc)
open scoped LaurentPolynomial

noncomputable section

namespace Binary

variable {k : Type u} [Field k] (D : Binary k) (i : Fin 2)
  {M : Type u} [AddCommGroup M] [Module k M] (δ : D.Overlap →ₗ[k] M)
  (ker : ∀ a, δ a = 0 ↔ ∃ f g, D.inc 0 f - D.inc 1 g = a)

include ker

theorem span_term (j : Fin D.r) (w : k[T;T⁻¹]) :
    δ (D.term j w) ∈ Submodule.span k {δ D.generator} := by
  induction w using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    rw [show D.term j (f + g) = D.term j f + D.term j g by rw [term, map_add, add_mul],
      map_add]
    exact Submodule.add_mem _ hf hg
  | C_mul_T n c =>
    rcases ranges_or_gap D j n with pos | neg | ⟨last, rfl⟩
    · have eq : LaurentPolynomial.C c * T n = toLaurent (C c * X ^ n.toNat) := by
        rw [toLaurent_C_mul_X_pow, Int.toNat_of_nonneg pos]
      have h (f : D.Chart 0) : δ (D.inc 0 f) = 0 :=
        (ker _).mpr ⟨f, 0, by rw [map_zero, sub_zero]⟩
      rw [eq, D.term_zero, h]
      exact Submodule.zero_mem _
    · let m := (-n - (D.d * j.val : ℕ) : ℤ).toNat
      have e : -(m : ℤ) - (D.d * j.val : ℕ) = n := by dsimp [m]; omega
      have eq : LaurentPolynomial.C c * T n = negative (D.d * j.val) (C c * X ^ m) := by
        rw [negative_term, e]
      rw [eq, D.term_one]
      have h (g : D.Chart 1) : δ (D.inc 1 g) = 0 :=
        (ker _).mpr ⟨0, -g, by rw [map_zero, map_neg, zero_sub, neg_neg]⟩
      rw [h]
      exact Submodule.zero_mem _
    · rw [show j = D.last from Fin.ext last, D.term_last, map_smul]
      exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩

theorem cokernel (surj : Function.Surjective δ) : Module.finrank k M = 1 := by
  have ne : δ D.generator ≠ 0 := by
    intro eq
    obtain ⟨f, g, e⟩ := (ker _).mp eq
    exact D.nonzero_class f g e.symm
  have top : Submodule.span k {δ D.generator} = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a, rfl⟩ := surj x
    rw [← D.sum_coeffL a, map_sum]
    exact Submodule.sum_mem _ (fun j _ ↦ D.span_term δ ker j (D.coeffL a j))
  rw [← finrank_top k M, ← top, finrank_span_singleton ne]

end Binary

end

end Surfaces.Eff
