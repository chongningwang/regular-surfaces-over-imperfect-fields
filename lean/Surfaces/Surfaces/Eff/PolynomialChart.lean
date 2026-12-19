/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlphaCover
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.RingTheory.RegularLocalRing.Basic

/-! # Polynomial charts for the generic twist

Keep the parameter and its denominators explicit. In a local equation
$z^p=tu$, where $u$ comes from the original affine ring and is a unit,
we can use $z$ in place of the old variable $t$.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial
open scoped nonZeroDivisors

namespace Twist

variable (A : Type*) [CommRing A] {B : Type*} [CommRing B] [Algebra A B]

/-- The algebra is obtained from one polynomial variable by localization. -/
structure Chart (t : B) : Prop where
  trans : Transcendental A t
  fraction (x : B) : ∃ d n : A[X], IsUnit (aeval t d) ∧ x * aeval t d = aeval t n

namespace Chart

variable {A} {t : B} (h : Chart A t)

include h in
theorem localization :
    let _ := (aeval t : A[X] →ₐ[A] B).toRingHom.toAlgebra
    ∃ M : Submonoid A[X], M ≤ (A[X])⁰ ∧ IsLocalization M B := by
  intro alg
  let M := (IsUnit.submonoid B).comap (algebraMap A[X] B)
  have inj : Function.Injective (algebraMap A[X] B) := transcendental_iff_injective.mp h.trans
  refine ⟨M, ?_, ⟨⟨fun r ↦ r.property, ?_, fun {x y} e ↦ ⟨1, by rw [inj e]⟩⟩⟩⟩
  · intro d hd
    exact mem_nonZeroDivisors_of_injective inj (IsUnit.mem_nonZeroDivisors hd)
  · intro x
    obtain ⟨d, n, u, e⟩ := h.fraction x
    exact ⟨⟨n, d, u⟩, e⟩

include h in
theorem regular [IsRegularRing A] : IsRegularRing B := by
  let _ := (aeval t : A[X] →ₐ[A] B).toRingHom.toAlgebra
  obtain ⟨M, -, loc⟩ := h.localization
  exact TauCeti.IsRegularRing.of_isLocalization M B

include h in
theorem domain [IsDomain A] : IsDomain B := by
  let _ := (aeval t : A[X] →ₐ[A] B).toRingHom.toAlgebra
  obtain ⟨M, le, loc⟩ := h.localization
  exact IsLocalization.isDomain_of_le_nonZeroDivisors B le

variable {D : Type*} [CommRing D] [Algebra B D] [Algebra A D] [IsScalarTower A B D]

include h in
theorem root [IsDomain A] (inj : Function.Injective (algebraMap B D))
    {z : D} {u : Aˣ} {p : ℕ} (rel : algebraMap B D t = z ^ p * algebraMap A D u)
    (gen : Algebra.adjoin B {z} = ⊤) : Chart A z := by
  constructor
  · intro alg
    have bad := (alg.pow p).mul (isAlgebraic_algebraMap (A := D) (u : A))
    rw [← rel] at bad
    obtain ⟨P, hp, e⟩ := bad
    rw [aeval_algebraMap_apply, ← map_zero (algebraMap B D)] at e
    exact h.trans ⟨P, hp, inj e⟩
  intro x
  have mem : x ∈ Algebra.adjoin B ({z} : Set D) := gen.symm ▸ (show x ∈ (⊤ : Subalgebra B D)
    from trivial)
  induction mem using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨1, X, by simp⟩
  | algebraMap b =>
    obtain ⟨d, n, u', e⟩ := h.fraction b
    let F : A[X] := X ^ p * C (u : A)
    have sub (a : A[X]) : aeval z (a.comp F) = algebraMap B D (aeval t a) := by
      rw [aeval_comp, ← aeval_algebraMap_apply D, rel]
      simp only [F, map_mul, map_pow, aeval_X, aeval_C]
    exact ⟨d.comp F, n.comp F, by rw [sub]; exact u'.map _,
      by rw [sub, sub, ← map_mul, e]⟩
  | add a b _ _ ha hb =>
    obtain ⟨d, n, hd, ea⟩ := ha
    obtain ⟨e, m, he, eb⟩ := hb
    refine ⟨d * e, n * e + m * d, by rw [map_mul]; exact hd.mul he, ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← ea, ← eb]
    ring
  | mul a b _ _ ha hb =>
    obtain ⟨d, n, hd, ea⟩ := ha
    obtain ⟨e, m, he, eb⟩ := hb
    refine ⟨d * e, n * m, by rw [map_mul]; exact hd.mul he, ?_⟩
    rw [map_mul, map_mul, ← ea, ← eb]
    ring

end Chart

attribute [local instance] Polynomial.algebra

theorem parameter (k : Type*) [Field k] [Algebra k A] [IsDomain A] [Algebra k B]
    [Algebra (RatFunc k) B] [IsScalarTower k (RatFunc k) B] [IsScalarTower k A B]
    [Algebra.IsPushout k (RatFunc k) A B] :
    Chart A (algebraMap (RatFunc k) B RatFunc.X) := by
  let t := algebraMap (RatFunc k) B RatFunc.X
  let _ := (aeval t : A[X] →ₐ[A] B).toRingHom.toAlgebra
  let _ := ((algebraMap (RatFunc k) B).comp (algebraMap k[X] (RatFunc k))).toAlgebra
  have : IsScalarTower k[X] (RatFunc k) B := .of_algebraMap_eq' rfl
  have : IsScalarTower A A[X] B := .of_algebraMap_eq (fun a ↦ (aeval t).commutes a |>.symm)
  have : IsScalarTower k A[X] B := .to₁₃₄ _ A _ _
  have : IsScalarTower k[X] A[X] B := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap (RatFunc k) B (algebraMap k[X] (RatFunc k) a) =
      aeval t (a.map (algebraMap k A))
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
  have : Algebra.IsPushout k[X] (RatFunc k) A[X] B :=
    (Algebra.IsPushout.comp_iff k k[X] A A[X]).mp inferInstance
  let M := Algebra.algebraMapSubmonoid A[X] (k[X])⁰
  have : IsLocalization M B := (Algebra.isLocalization_iff_isPushout (k[X])⁰
    (RatFunc k)).mpr (Algebra.IsPushout.symm inferInstance)
  have le : M ≤ (A[X])⁰ :=
    map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective k[X] A[X]) le_rfl
  refine ⟨transcendental_iff_injective.mpr (IsLocalization.injective B le), fun b ↦ ?_⟩
  obtain ⟨⟨n, d⟩, h⟩ := IsLocalization.surj M b
  exact ⟨d.val, n, IsLocalization.map_units B d, h⟩

end Twist

end Surfaces.Eff
