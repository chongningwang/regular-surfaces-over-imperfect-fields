/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryRegular
public import TauCeti.RingTheory.Derivation.Quotient

/-! # Lifting absolute derivations to monic covers
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

noncomputable section

namespace RootAlgebra

variable {R : Type u} [CommRing R]

/-- A vector field tangent to a principal hypersurface descends to it. -/
theorem descends (δ : Derivation ℤ R R) {h : R} (e : δ h = 0) :
    let B := R ⧸ Ideal.span {h}
    ∃ d : Derivation ℤ B B, ∀ a, d (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (δ a) := by
  let I := Ideal.span {h}
  let B := R ⧸ I
  let φ := (Algebra.linearMap R B).compDer δ
  have kill : ∀ a ∈ I, φ a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    change Ideal.Quotient.mk I (δ (h * b)) = 0
    rw [Derivation.leibniz, e, smul_zero, add_zero, smul_eq_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self h), zero_mul]
  exact ⟨φ.liftQuotient I kill, fun x ↦ Derivation.liftQuotient_mk I φ kill x⟩

theorem extends_root (n : ℕ) (δ : Derivation ℤ R R) {h : R} (e : δ h = 0) :
    ∃ d : Derivation ℤ (RootAlgebra n h) (RootAlgebra n h),
      ∀ a, d (algebraMap R _ a) = algebraMap R _ (δ a) := by
  obtain ⟨d, hd⟩ := descends (coeffDer δ)
    (show coeffDer δ (X ^ n - C h) = 0 by rw [coeffDer_eq, e, map_zero, neg_zero])
  refine ⟨d, fun a ↦ ?_⟩
  have eq := hd (C a)
  erw [coeffDer_C δ a] at eq
  exact eq

end RootAlgebra

namespace Binary

open RootAlgebra

variable {R : Type u} [CommRing R] (D : Binary R) (i : Fin 2)

theorem extends_chart (δ : Derivation ℤ R R) (ha : δ D.a = 0) (hb : δ D.b = 0) :
    ∃ d : Derivation ℤ (D.Chart i) (D.Chart i),
      ∀ a : R, d (algebraMap R _ a) = algebraMap R _ (δ a) := by
  have zero : coeffDer δ (D.branch i) = 0 := by
    unfold branch
    split <;> simp [Derivation.leibniz, ha, hb]
  obtain ⟨d, hd⟩ := extends_root D.r (coeffDer δ) zero
  refine ⟨d, fun a ↦ ?_⟩
  have eq := hd (C a)
  erw [coeffDer_C δ a] at eq
  exact eq

end Binary

end

end Surfaces.Eff
