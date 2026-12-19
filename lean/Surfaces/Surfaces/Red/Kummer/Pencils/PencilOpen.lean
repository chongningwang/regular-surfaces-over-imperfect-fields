/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.ClassGroups.GenericClasses
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-! # Testing a pencil on a principal open -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

/-- A fixed divisor interferes with cancellation in only finitely many fibers. -/
theorem finite_bad_cancellation [IsNoetherianRing A] (t d : A) :
    {a : k | ∃ y : A, ¬ d ∣ y ∧ d ∣ (t - algebraMap k A a) * y}.Finite := by
  let M := A ⧸ Ideal.span {d}
  let bad (P : Ideal A) := {a : k | t - algebraMap k A a ∈ P}
  have fs : (⋃ P ∈ associatedPrimes A M, bad P).Finite := by
    apply (associatedPrimes.finite A M).biUnion
    intro P hp
    have := (show IsAssociatedPrime P M from hp).isPrime
    apply Set.Subsingleton.finite
    intro a ha b hb
    by_contra h
    apply P.notMem_of_isUnit ((sub_ne_zero.mpr h).isUnit.map (algebraMap k A))
    rw [map_sub, show algebraMap k A a - algebraMap k A b =
      (t - algebraMap k A b) - (t - algebraMap k A a) by abel]
    exact P.sub_mem hb ha
  apply fs.subset
  rintro a ⟨y, hy, h⟩
  have mem : t - algebraMap k A a ∈ ⋃ P ∈ associatedPrimes A M, (P : Set A) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    refine ⟨Ideal.Quotient.mk (Ideal.span {d}) y, ?_, ?_⟩
    · exact fun e ↦ hy (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e))
    · change Ideal.Quotient.mk (Ideal.span {d}) ((t - algebraMap k A a) * y) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  simp only [Set.mem_iUnion] at mem ⊢
  exact mem

variable [IsDomain A]

/-- The fiber ideal is saturated for powers of the equation of the omitted divisor. -/
theorem fiber_contraction {d x : A} (hd : d ≠ 0) (reg : ∀ y, d ∣ x * y → d ∣ y)
    (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away d B] :
    (Ideal.span {algebraMap A B x}).comap (algebraMap A B) = Ideal.span {x} := by
  rw [← Set.image_singleton, ← Ideal.map_span]
  refine le_antisymm ?_ Ideal.le_comap_map
  intro z hz
  obtain ⟨_, ⟨n, rfl⟩, h⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers d) B _ z).mp hz
  rw [Ideal.mem_span_singleton] at h ⊢
  change x ∣ d ^ n * z at h
  clear hz
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    rw [pow_succ', mul_assoc] at h
    obtain ⟨y, hy⟩ := h
    obtain ⟨w, rfl⟩ := reg y ⟨_, hy.symm⟩
    rw [mul_left_comm x] at hy
    exact ⟨w, mul_left_cancel₀ hd hy⟩

variable {t : A} (B : Type u) [CommRing B] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B]

/-- A good pencil on a principal open extends whenever its parameter is regular. -/
theorem GoodPencil.of_away [IsNoetherianRing A] {d : A} (hd : d ≠ 0)
    [IsLocalization.Away d B] (ht : GoodPencil k (algebraMap A B t)) : GoodPencil k t := by
  obtain ⟨tr, s, fs, good⟩ := ht
  have tr' : Transcendental k t :=
    fun h ↦ tr (h.algHom (IsScalarTower.toAlgHom k A B))
  refine ⟨tr', _, fs.union (finite_bad_cancellation (k := k) t d), fun a ha ↦ ?_⟩
  have reg : ∀ y, d ∣ (t - algebraMap k A a) * y → d ∣ y := by
    intro y h
    exact of_not_not fun hy ↦ ha (.inr ⟨y, hy, h⟩)
  rw [← Ideal.span_singleton_prime (pencil_ne_zero tr' a), ← Ideal.span_singleton_eq_top,
    ← fiber_contraction hd reg B, map_sub, ← IsScalarTower.algebraMap_apply]
  rcases good a (fun h ↦ ha (.inl h)) with hp | hu
  · have := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    exact .inl (Ideal.comap_isPrime _ _)
  · rw [Ideal.span_singleton_eq_top.mpr hu, Ideal.comap_top]
    exact .inr rfl

omit [IsDomain A] in
/-- Restriction to any nonempty localization preserves good pencils. -/
theorem GoodPencil.localize (S : Submonoid A) (hS : S ≤ nonZeroDivisors A)
    [IsLocalization S B] (ht : GoodPencil k t) : GoodPencil k (algebraMap A B t) := by
  obtain ⟨tr, s, fs, good⟩ := ht
  have inj := IsLocalization.injective B hS
  have tr' : Transcendental k (algebraMap A B t) := by
    apply transcendental_iff.mpr
    intro f h
    apply transcendental_iff.mp tr f
    apply inj
    rw [map_zero]
    change (IsScalarTower.toAlgHom k A B) _ = _
    rwa [← Polynomial.aeval_algHom_apply]
  refine ⟨tr', s, fs, fun a ha ↦ ?_⟩
  rw [← Ideal.span_singleton_prime (pencil_ne_zero tr' a), ← Ideal.span_singleton_eq_top,
    IsScalarTower.algebraMap_apply k A B, ← map_sub, ← Set.image_singleton, ← Ideal.map_span]
  by_cases dis : Disjoint (S : Set A) (Ideal.span {t - algebraMap k A a} : Ideal A)
  · rcases good a ha with hp | hu
    · exact .inl (IsLocalization.isPrime_of_isPrime_disjoint S B _
        ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) dis)
    · rw [Ideal.span_singleton_eq_top.mpr hu, Ideal.map_top]
      exact .inr rfl
  · obtain ⟨x, hx, mem⟩ := Set.not_disjoint_iff.mp dis
    exact .inr (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ mem)
      (IsLocalization.map_units B (⟨x, hx⟩ : S)))

open Polynomial

/-- Projection on the affine line factor of a cylinder. -/
theorem cylinder_pencil (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] :
    GoodPencil k (X : R[X]) := by
  refine ⟨?_, ∅, Set.finite_empty, fun a _ ↦ Or.inl ?_⟩
  · exact (transcendental_X R).restrictScalars (algebraMap k R).injective
  · rw [Polynomial.algebraMap_apply]
    exact prime_X_sub_C _

/-- The parameter can be checked on any common principal chart of the surface
and a cylinder, even when the original fibers acquire extra components. -/
theorem pencil_of_cylinder [IsNoetherianRing A] {d : A} (hd : d ≠ 0)
    [IsLocalization.Away d B] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra R[X] B] [IsScalarTower k R[X] B]
    (S : Submonoid R[X]) (hS : S ≤ nonZeroDivisors R[X]) [IsLocalization S B]
    (he : algebraMap A B t = algebraMap R[X] B X) : GoodPencil k t := by
  apply GoodPencil.of_away B hd
  rw [he]
  exact (cylinder_pencil k R).localize B S hS

end Surfaces.Red.Kummer
