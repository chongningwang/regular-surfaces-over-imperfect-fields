/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Pencils.GenericRestriction
public import TauCeti.RingTheory.OrderOfVanishing

/-! # Principal fibers and finite exceptional sets on an affine scheme -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.WeilDivisor

namespace Surfaces.Red.Kummer

universe u

open IsLocalRing

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]

/-- The divisor of a prime element consists of its single height-one prime
with multiplicity one. -/
theorem prime_class_zero (x : CodimensionOnePoint (Spec (.of A))) {a : A}
    (ha : Prime a) (mem : a ∈ x.val.asIdeal) :
    (OrderSystem.ofScheme (Spec (.of A))).divisorClass (Finsupp.single x 1) = 0 := by
  let X := Spec (.of A)
  let s := (Scheme.ΓSpecIso (.of A)).inv a
  let g := X.germToFunctionField ⊤ s
  have nz : g ≠ 0 := by
    have hs : s ≠ 0 := (map_ne_zero_iff (Scheme.ΓSpecIso (.of A)).inv.hom
      (ConcreteCategory.bijective_of_isIso _).1).mpr ha.ne_zero
    exact (map_ne_zero_iff _ (X.germToFunctionField_injective ⊤)).mpr hs
  let u := Additive.ofMul (Units.mk0 g nz)
  rw [OrderSystem.divisorClass_eq_zero_iff, OrderSystem.mem_principalSubgroup]
  refine ⟨u, WeilDivisor.ext fun y ↦ ?_⟩
  rw [OrderSystem.coeff_principalDivisor, OrderSystem.ofScheme_ord, SchemeWeilDivisor.orderAt_apply]
  change X.ord g y = (Finsupp.single x (1 : ℤ)) y
  have span (z : CodimensionOnePoint X) (h : a ∈ z.val.asIdeal) :
      z.val.asIdeal = Ideal.span {a} := by
    have : z.val.asIdeal.IsPrime := z.val.isPrime
    exact Ideal.eq_span_singleton_of_height_eq_one
      ((idealHeight_eq_coheight (.of A) z.val).trans z.property) h ha
  have : y.val.asIdeal.IsPrime := y.val.isPrime
  let R := X.presheaf.stalk y.val
  let : Algebra A R := StructureSheaf.stalkAlgebra A y.val
  have : IsLocalization.AtPrime R y.val.asIdeal := StructureSheaf.IsLocalization.to_stalk A _
  have ord : X.ord g y = (Ring.ord R (algebraMap A R a)).toNat := by
    unfold g
    rw [← X.algebraMap_germ_eq_germToFunctionField (x := y.val) (by trivial),
      Scheme.ord_algebraMap_stalk y.property]
    rfl
  rw [ord]
  by_cases eq : y = x
  · have h : a ∈ y.val.asIdeal := eq.symm ▸ mem
    have gen := IsLocalization.AtPrime.map_eq_maximalIdeal y.val.asIdeal R
    rw [span y h, Ideal.map_span, Set.image_singleton] at gen
    have one : Ring.ord R (algebraMap A R a) = 1 := by
      rw [Ring.ord, gen, Module.length_eq_one_iff, isSimpleModule_iff_isCoatom]
      exact (maximalIdeal.isMaximal _).out
    rw [one, ENat.toNat_one, Nat.cast_one,
      show (Finsupp.single x (1 : ℤ)) y = 1 by rw [eq, Finsupp.single_eq_same]]
  · have out : a ∉ y.val.asIdeal := by
      intro hy
      exact eq (Subtype.ext (PrimeSpectrum.ext ((span y hy).trans (span x mem).symm)))
    have unit := (IsLocalization.AtPrime.isUnit_to_map_iff R y.val.asIdeal a).mpr out
    rw [(TauCeti.Ring.ord_eq_zero_iff _).mpr unit, ENat.toNat_zero, Nat.cast_zero,
      Finsupp.single_eq_of_ne eq]

/-- Each nonzero equation contributes only finitely many vertical primes. -/
theorem finite_primes_over {a : A} (ha : a ≠ 0) :
    {x : CodimensionOnePoint (Spec (.of A)) | a ∈ x.val.asIdeal}.Finite := by
  let f := fun x : CodimensionOnePoint (Spec (.of A)) ↦ x.val.asIdeal
  have inj : Function.Injective f := fun _ _ e ↦ Subtype.ext (PrimeSpectrum.ext e)
  apply ((Ideal.span {a}).finite_minimalPrimes_of_isNoetherianRing.preimage inj.injOn).subset
  intro x hx
  have one : x.val.asIdeal.height = 1 := (idealHeight_eq_coheight _ _).trans x.property
  have : x.val.asIdeal.IsPrime := x.val.isPrime
  change x.val.asIdeal ∈ (Ideal.span {a}).minimalPrimes
  exact Ideal.mem_minimalPrimes_of_height_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    (one.trans_le (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ha)))

end Surfaces.Red.Kummer
