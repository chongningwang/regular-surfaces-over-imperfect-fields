/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Pencils.PlaneChart
public import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Testing a line section at its generic point -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

open scoped TensorProduct

/-- Flatness embeds the full pullback into the algebra over the generic point. -/
theorem fiber_embedding {R : Type u} [CommRing R] (B : Type u)
    [CommRing B] [Algebra R B] [Module.Flat R B] (P : Ideal R) [P.IsPrime] :
    ∃ f : B ⧸ P.map (algebraMap R B) →+* P.Fiber B, Function.Injective f := by
  let j := IsScalarTower.toAlgHom R (R ⧸ P) P.ResidueField
  let g := Algebra.TensorProduct.map (AlgHom.id R B) j
  have inj : Function.Injective g :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := B) j.toLinearMap
      P.injective_algebraMap_quotient_residueField
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B P
  let c := Algebra.TensorProduct.comm R B P.ResidueField
  exact ⟨c.toRingHom.comp (g.toRingHom.comp e.toRingHom),
    c.injective.comp (inj.comp e.injective)⟩

theorem prime_map_of_domain_fiber {R : Type u} [CommRing R] (B : Type u)
    [CommRing B] [Algebra R B] [Module.Flat R B] (P : Ideal R) [P.IsPrime]
    (dom : IsDomain (P.Fiber B)) : (P.map (algebraMap R B)).IsPrime := by
  obtain ⟨f, hf⟩ := fiber_embedding B P
  exact (Ideal.Quotient.isDomain_iff_prime _).mp (Function.Injective.isDomain f hf)

variable {k : Type u} [Field k]

/-- A nonvertical line with slope parameter m and intercept a. -/
@[expose] def lineEquation (m a : k) : Plane k :=
  MvPolynomial.X 0 - MvPolynomial.C m * MvPolynomial.X 1 - MvPolynomial.C a

open Polynomial

theorem line_prime (m a : k) : Prime (lineEquation m a) := by
  rw [← MulEquiv.prime_iff (MvPolynomial.finSuccEquiv k 1)]
  have coeff (b : k) : MvPolynomial.finSuccEquiv k 1 (MvPolynomial.C b) =
      C (MvPolynomial.C b) := (MvPolynomial.finSuccEquiv k 1).commutes b
  unfold lineEquation
  rw [map_sub, map_sub, map_mul, MvPolynomial.finSuccEquiv_X_zero,
    show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl, MvPolynomial.finSuccEquiv_X_succ,
    coeff, coeff,
    ← map_mul, sub_sub, ← map_add]
  exact prime_X_sub_C _

abbrev lineIdeal (m a : k) : Ideal (Plane k) := Ideal.span {lineEquation m a}

instance (m a : k) : (lineIdeal m a).IsPrime :=
  (Ideal.span_singleton_prime (line_prime m a).ne_zero).mpr (line_prime m a)

theorem prime_line_of_domain_fiber (B : Type u) [CommRing B] [IsDomain B]
    [Algebra (Plane k) B] [Module.Flat (Plane k) B] (m a : k)
    (dom : IsDomain ((lineIdeal m a).Fiber B)) :
    Prime (algebraMap (Plane k) B (lineEquation m a)) := by
  have inj := FaithfulSMul.algebraMap_injective (Plane k) B
  apply (Ideal.span_singleton_prime (map_ne_zero_of_mem_nonZeroDivisors _ inj
    (mem_nonZeroDivisors_of_ne_zero (line_prime m a).ne_zero))).mp
  simpa only [lineIdeal, Ideal.map_span, Set.image_singleton] using
    prime_map_of_domain_fiber B (lineIdeal m a) dom

/-- Bertini input restricted to the generic points of lines in the plane.
The two variables of D are the intercept and the slope, in that order. -/
@[expose] def LineFibers (k : Type u) [Field k] : Prop :=
  ∀ (B : Type u) [CommRing B] [IsDomain B] [Algebra (Plane k) B]
    [Algebra.IsStandardEtale (Plane k) B],
    ∃ D : k[X][X], D ≠ 0 ∧ ∀ m a : k, (D.eval (C m)).eval a ≠ 0 →
      IsDomain ((lineIdeal m a).Fiber B)

/-- Choose a slope whose exceptional polynomial does not vanish identically. -/
theorem choose_slope [Infinite k] {D : k[X][X]} (hd : D ≠ 0) :
    ∃ m : k, D.eval (C m) ≠ 0 := by
  by_contra! h
  apply hd
  apply eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective (C_injective (R := k))).mono
  rintro _ ⟨m, rfl⟩
  exact h m

end Surfaces.Red.Kummer
