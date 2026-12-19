/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Pencils.LineFiber
import TauCeti.RingTheory.Etale.Connected
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-! # Components of a plane section -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

variable {k : Type u} [Field k] (B : Type u) [CommRing B] [IsDomain B]
  [Algebra (Plane k) B] [Algebra.IsStandardEtale (Plane k) B]

/-- For each fixed slope the generic points of all but finitely many parallel
lines are in the image of the chart. -/
theorem line_nonempty (m : k) :
    ∃ s : Set k, s.Finite ∧ ∀ a ∉ s, Nontrivial ((lineIdeal m a).Fiber B) := by
  have op : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap (Plane k) B))) := by
    simpa using PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation _ isOpen_univ
  obtain ⟨Q⟩ : Nonempty (PrimeSpectrum B) := inferInstance
  obtain ⟨_, ⟨d, rfl⟩, hd, le⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_range_self Q) op
  have nz : d ≠ 0 := by
    rintro rfl
    simp at hd
  let t : Plane k := MvPolynomial.X 0 - MvPolynomial.C m * MvPolynomial.X 1
  refine ⟨_, finite_bad_cancellation (k := k) t d, fun a ha ↦ ?_⟩
  let P : PrimeSpectrum (Plane k) := ⟨lineIdeal m a, inferInstance⟩
  apply (PrimeSpectrum.nontrivial_iff_mem_rangeComap (S := B) P).mpr
  apply le
  change d ∉ lineIdeal m a
  intro h
  obtain ⟨y, eq⟩ := Ideal.mem_span_singleton.mp h
  apply ha
  refine ⟨y, ?_, show d ∣ lineEquation m a * y by rw [← eq]⟩
  rintro ⟨z, hz⟩
  have cancel : y ≠ 0 := by
    rintro rfl
    simp [nz] at eq
  apply (line_prime m a).not_isUnit
  have : y * 1 = y * (lineEquation m a * z) := by
    rw [← mul_assoc, mul_comm y (lineEquation m a), ← eq, ← hz, mul_one]
  exact isUnit_of_dvd_one ⟨z, mul_left_cancel₀ cancel this⟩

omit [IsDomain B] in
/-- Every line section is reduced, even in the exceptional directions.
Flatness embeds its coordinate ring into the étale algebra over the line's field. -/
theorem line_reduced (m a : k) :
    IsReduced (B ⧸ (lineIdeal m a).map (algebraMap (Plane k) B)) := by
  let P := lineIdeal m a
  have := Algebra.FormallyUnramified.isReduced_of_field P.ResidueField (P.Fiber B)
  obtain ⟨f, hf⟩ := fiber_embedding B P
  exact isReduced_of_injective f hf

/-- Once the fiber is nonempty, trivial idempotents certify integrality. -/
theorem prime_line_of_idempotents (m a : k) [Nontrivial ((lineIdeal m a).Fiber B)]
    (h : ∀ e : (lineIdeal m a).Fiber B, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Prime (algebraMap (Plane k) B (lineEquation m a)) := by
  have := TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr h
  exact prime_line_of_domain_fiber B m a
    (TauCeti.Algebra.Etale.isDomain_of_connectedSpace (lineIdeal m a).ResidueField _)

/-- In a single direction it suffices to rule out nontrivial idempotents
over the function fields of all but finitely many parallel lines. -/
@[expose] def ParallelLines (k : Type u) [Field k] : Prop :=
  ∀ (S : Type u) [CommRing S] [IsDomain S] [Algebra (Plane k) S]
    [Algebra.IsStandardEtale (Plane k) S],
    ∃ m : k, ∃ s : Set k, s.Finite ∧ ∀ a ∉ s, ∀ e : (lineIdeal m a).Fiber S,
      IsIdempotentElem e → e = 0 ∨ e = 1

open Polynomial

theorem LineFibers.parallel [Infinite k] (test : LineFibers k) : ParallelLines k := by
  intro S _ _ _ _
  obtain ⟨D, hd, good⟩ := test S
  obtain ⟨m, hm⟩ := choose_slope hd
  refine ⟨m, _, finite_setOfPred_isRoot hm, fun a ha e he ↦ ?_⟩
  have := good m a ha
  exact he.eq_zero_or_one

/-- The parameter comes from the plane, so it descends if both coordinates extend. -/
theorem ParallelLines.direction [Infinite k] (test : ParallelLines k)
    [Algebra k B] [IsScalarTower k (Plane k) B] :
    ∃ z : Plane k, GoodPencil k (algebraMap (Plane k) B z) := by
  obtain ⟨m, s, hs, good⟩ := test B
  obtain ⟨u, hu, ne⟩ := line_nonempty B m
  have fs := hs.union hu
  let z : Plane k := MvPolynomial.X 0 - MvPolynomial.C m * MvPolynomial.X 1
  let t := algebraMap (Plane k) B z
  have prime (a : k) (ha : a ∉ s ∪ u) : Prime (t - algebraMap k B a) := by
    have := ne a (fun h ↦ ha (.inr h))
    rw [IsScalarTower.algebraMap_apply k (Plane k) B]
    unfold t
    rw [← map_sub]
    exact prime_line_of_idempotents B m a (good a (fun h ↦ ha (.inl h)))
  refine ⟨z, ?_, _, fs, fun a ha ↦ .inl (prime a ha)⟩
  obtain ⟨a, ha⟩ := fs.exists_notMem
  have hp := prime a ha
  exact fun h ↦ hp.not_isUnit
    ((h.isIntegral.sub (isIntegral_algebraMap (x := a))).isUnit hp.ne_zero)

theorem ParallelLines.pencil [Infinite k] (test : ParallelLines k)
    [Algebra k B] [IsScalarTower k (Plane k) B] : ∃ t : B, GoodPencil k t := by
  obtain ⟨z, hz⟩ := test.direction B
  exact ⟨_, hz⟩

/-- A general direction gives a pencil with integral general fibers. -/
theorem LineFibers.pencil [Infinite k] (test : LineFibers k)
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra (Plane k) B]
    [IsScalarTower k (Plane k) B] [Algebra.IsStandardEtale (Plane k) B] :
    ∃ t : B, GoodPencil k t :=
  test.parallel.pencil B

end Surfaces.Red.Kummer
