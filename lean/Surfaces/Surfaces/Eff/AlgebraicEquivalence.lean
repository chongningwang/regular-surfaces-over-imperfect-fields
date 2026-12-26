/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FamilyEuler

/-! # Algebraic equivalence and the geometric Néron–Severi group

On a scheme over an algebraically closed field take the subgroup generated
by differences between two fibers of a line bundle in a connected affine
family of finite type. The definition uses no intersection numbers.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass
open CategoryTheory.Limits hiding pullback

namespace Surfaces.Eff.Family

universe u

variable {K R : Type u} [Field K] [CommRing R] {P C : Scheme.{u}}
  {B : Scheme.{u}} {q : B ⟶ Spec (.of K)} {s : Spec (.of K) ⟶ B}

/-- Include the fiber at a rational parameter in a product. -/
@[expose] def slice (π : P ⟶ Spec (.of K)) (hs : s ≫ q = 𝟙 _) : P ⟶ Limits.pullback π q :=
  pullback.lift (𝟙 _) (π ≫ s) (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id])

theorem square (π : P ⟶ Spec (.of K)) (hs : s ≫ q = 𝟙 _) :
    IsPullback (slice π hs) π (pullback.snd π q) s := by
  apply IsPullback.of_right _ (show slice π hs ≫ pullback.snd π q = π ≫ s from
    pullback.lift_snd ..) (IsPullback.of_hasPullback π q)
  rw [slice, pullback.lift_fst, hs]
  exact IsPullback.of_id_fst

/-- A single difference of fibers, written additively in the Picard group. -/
@[expose] def difference (π : P ⟶ Spec (.of K)) (D : Additive (LineBundleClass P)) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : Algebra K R) (_ : Algebra.FiniteType K R)
    (_ : ConnectedSpace (PrimeSpectrum R)) (s t : Spec (.of K) ⟶ Spec (.of R))
    (hs : s ≫ Spec.algebraMap K R = 𝟙 _) (ht : t ≫ Spec.algebraMap K R = 𝟙 _)
    (L : LineBundleClass (Limits.pullback π (Spec.algebraMap K R))),
    D = Additive.ofMul (pullback (slice π hs) L) - Additive.ofMul (pullback (slice π ht) L)

/-- The subgroup of classes algebraically equivalent to zero. -/
@[expose] def algebraic (π : P ⟶ Spec (.of K)) : Submodule ℤ (Additive (LineBundleClass P)) :=
  Submodule.span ℤ {D | difference π D}

/-- The Picard group modulo algebraic equivalence. -/
abbrev NeronSeveri (π : P ⟶ Spec (.of K)) :=
  Additive (LineBundleClass P) ⧸ algebraic π

private def periods (χ : LineBundleClass P → ℤ) : AddSubgroup (Additive (LineBundleClass P)) where
  carrier := {D | ∀ A, χ (A * D.toMul) = χ A}
  zero_mem' := fun A ↦ by simp
  add_mem' := by
    intro D E h k A
    change χ (A * (D.toMul * E.toMul)) = χ A
    rw [← mul_assoc, k, h]
  neg_mem' := by
    intro D h A
    change χ (A * D.toMul⁻¹) = χ A
    simpa using (h (A * D.toMul⁻¹)).symm

/-- An invariant constant in families is unchanged modulo algebraic equivalence.
Twisting the family by a fixed line avoids any additivity hypothesis on the invariant. -/
theorem invariant {π : P ⟶ Spec (.of K)} (χ : LineBundleClass P → ℤ)
    (const : ∀ {R : Type u} [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
      [ConnectedSpace (PrimeSpectrum R)] (L : LineBundleClass (Limits.pullback π
        (Spec.algebraMap K R))) {s t : Spec (.of K) ⟶ Spec (.of R)}
      (hs : s ≫ Spec.algebraMap K R = 𝟙 _) (ht : t ≫ Spec.algebraMap K R = 𝟙 _),
      χ (pullback (slice π hs) L) = χ (pullback (slice π ht) L))
    {D : Additive (LineBundleClass P)} (hD : D ∈ algebraic π) : χ D.toMul = χ 1 := by
  have le : algebraic π ≤ AddSubgroup.toIntSubmodule (periods χ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨R, _, _, _, _, s, t, hs, ht, L, rfl⟩
    intro A
    let X := pullback (slice π hs) L
    let Y := pullback (slice π ht) L
    change χ (A * (X / Y)) = χ A
    have w := const (pullback (pullback.fst π (Spec.algebraMap K R)) (A / Y) * L) hs ht
    rw [pullback_mul, pullback_mul (slice π ht), pullback_comp, pullback_comp (slice π ht),
      slice, slice, pullback.lift_fst, pullback.lift_fst, pullback_id] at w
    change χ (A / Y * X) = χ (A / Y * Y) at w
    rw [div_mul_cancel, div_mul_eq_mul_div, mul_div_assoc] at w
    exact w
  have e : ∀ A, χ (A * D.toMul) = χ A := le hD
  simpa using e 1

end Surfaces.Eff.Family
