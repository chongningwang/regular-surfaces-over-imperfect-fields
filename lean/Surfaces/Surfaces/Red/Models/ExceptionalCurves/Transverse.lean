/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.ExceptionalCurves.Components
public import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Finding a prime through a closed point outside a finite list -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Exceptional

open RegularSurface

universe u

variable {k : Type u} [Field k] {X Z : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {σ : X ⟶ Z}

open IsLocalRing

/-- Prime avoidance and the principal ideal theorem work over arbitrary residue fields. -/
theorem fresh_prime {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    (dim : (maximalIdeal R).height = 2) {S : Set (PrimeSpectrum R)} (fin : S.Finite)
    (one : ∀ p ∈ S, p.asIdeal.height = 1) :
    ∃ p : PrimeSpectrum R, p ∉ S ∧ p.asIdeal.height = 1 := by
  let T := insert (⊥ : Ideal R) (PrimeSpectrum.asIdeal '' S)
  have finite : T.Finite := (fin.image _).insert _
  have avoid : ¬ (maximalIdeal R : Set R) ⊆ ⋃ I ∈ T, (I : Set R) := by
    apply (Ideal.subset_union_prime_finite finite (f := id) ⊥ ⊥ ?_).not.mpr
    · rintro ⟨I, mem, le⟩
      have low := Ideal.height_mono le
      change (maximalIdeal R).height ≤ I.height at low
      rw [dim] at low
      rcases mem with rfl | ⟨p, hp, rfl⟩
      · rw [Ideal.height_bot] at low
        norm_num at low
      · rw [one p hp] at low
        norm_num at low
    · rintro I (rfl | ⟨p, _, rfl⟩) ne _
      · contradiction
      exact p.isPrime
  obtain ⟨a, ha, out⟩ := Set.not_subset.mp avoid
  have nz : a ≠ 0 := fun zero ↦ out (Set.mem_iUnion₂.mpr ⟨⊥, Set.mem_insert _ _, zero⟩)
  have nu : ¬ IsUnit a := ha
  have ht := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero nz) nu
  have le : Ideal.span {a} ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
  obtain ⟨P, hp, _⟩ := Ideal.exists_minimalPrimes_le le
  refine ⟨⟨P, hp.isPrime⟩, fun mem ↦ out ?_, ?_⟩
  · exact Set.mem_iUnion₂.mpr ⟨P, Set.mem_insert_of_mem _ ⟨_, mem, rfl⟩,
      hp.1.2 (Ideal.subset_span (Set.mem_singleton a))⟩
  exact le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hp)
    (ht.ge.trans (Ideal.height_mono hp.1.2))

include h in
/-- A given closed point lies on a prime curve outside any finite set of primes. -/
theorem through_point {x : X} (hx : IsClosed {x}) {S : Set (CodimensionOnePoint X)}
    (fin : S.Finite) : ∃ j : CodimensionOnePoint X, j ∉ S ∧ (j : X) ⤳ x := by
  have := h.integral
  have := h.proper
  have := h.regularScheme
  have eq := coheight_add_height_eq_topologicalKrullDim k x
  rw [h.dimension, Scheme.height_of_isClosed hx, WithBot.coe_zero, add_zero] at eq
  have dim : (maximalIdeal (X.presheaf.stalk x)).height = 2 := by
    apply WithBot.coe_eq_coe.mp
    rw [maximalIdeal_height_eq_ringKrullDim, ringKrullDim_stalk_eq_coheight]
    exact eq
  let f := X.fromSpecStalk x
  have ht (q : Spec (X.presheaf.stalk x)) : q.asIdeal.height = Order.coheight (f q) := by
    have e := Scheme.height_eq_ringKrullDim_fromSpecStalk X x q
    rw [ringKrullDim_stalk_eq_coheight] at e
    exact WithBot.coe_eq_coe.mp e
  have small := (fin.image (fun j : CodimensionOnePoint X ↦ (j : X))).preimage
    f.isEmbedding.injective.injOn
  obtain ⟨q, out, one⟩ := fresh_prime dim small (by
    rintro p ⟨j, _, hj⟩
    exact (ht p).trans ((congrArg Order.coheight hj.symm).trans j.property))
  exact ⟨⟨f q, (ht q).symm.trans one⟩, fun mem ↦ out ⟨_, mem, rfl⟩,
    ((IsLocalRing.specializes_closedPoint q).map f.continuous).trans
      (specializes_of_eq Scheme.fromSpecStalk_closedPoint)⟩

open AlgebraicGeometry.Scheme.IdealSheafData

/-- Each exceptional curve meets a nonexceptional prime. -/
theorem meeting_prime [IsModification σ] (t : Vertex σ) :
    ∃ j : CodimensionOnePoint X, ¬ IsClosed {σ (j : X)} ∧ 0 < h.entry t.val j := by
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨x, hx, cl⟩ := (isClosed_closure (s := {(t.val : X)})).exists_closed_singleton
    ⟨_, subset_closure rfl⟩
  obtain ⟨j, out, spec⟩ := through_point h cl (finite_exceptional h σ)
  have ne : t.val ≠ j := fun e ↦ out (e ▸ t.property)
  refine ⟨j, out, (h.entry_incidence ne).2.2.mpr ?_⟩
  have mem : x ∈ Set.range (prime t.val).subschemeι := by
    rw [range_subschemeι, prime, coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk]
    exact hx
  obtain ⟨a, rfl⟩ := mem
  refine ⟨a, ?_⟩
  change (prime t.val).subschemeι a ∈ ((prime j).support : Set X)
  rw [prime, coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk]
  exact specializes_iff_mem_closure.mp spec

end Surfaces.Red.Exceptional
