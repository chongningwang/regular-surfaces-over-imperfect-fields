/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.QuadraticTransform

/-! # Two generators at points on the exceptional fibre -/

public section

open IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

variable {R B : Type*} [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
  {x y : R} {t : B}

local notation "φ" => algebraMap R B

private theorem fibre_pid (gen : maximalIdeal R = Ideal.span {x, y}) (rel : φ x * t = φ y)
    (mono : Algebra.adjoin R {t} = ⊤) :
    IsPrincipalIdealRing (B ⧸ Ideal.span {φ x}) := by
  let J := Ideal.span {φ x}
  let q := Ideal.Quotient.mk J
  have le : maximalIdeal R ≤ J.comap φ := by
    rw [gen, Ideal.span_le]
    exact Set.insert_subset (Ideal.subset_span (by simp : φ x ∈ ({φ x} : Set B)))
      (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr ⟨t, rel.symm⟩))
  let e : ResidueField R →+* B ⧸ J := Ideal.Quotient.lift (maximalIdeal R) (q.comp φ)
    (fun _ h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (le h))
  let f := Polynomial.eval₂RingHom e (q t)
  apply IsPrincipalIdealRing.of_surjective f
  intro v
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  have hb : b ∈ Algebra.adjoin R {t} := mono.symm ▸ Algebra.mem_top
  change q b ∈ f.range
  induction hb using Algebra.adjoin_induction with
  | mem z hz =>
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨Polynomial.X, by simp [f]⟩
  | algebraMap a =>
    refine ⟨Polynomial.C (residue R a), ?_⟩
    change Polynomial.eval₂ e (q t) _ = _
    rw [Polynomial.eval₂_C]
    rfl
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | mul _ _ _ _ h k => rw [map_mul]; exact mul_mem h k

private theorem two_of_pid {u : B} (p : Ideal B) (mem : u ∈ p)
    [IsPrincipalIdealRing (B ⧸ Ideal.span {u})] :
    ∃ z : B, p = Ideal.span {u, z} := by
  let J := Ideal.span {u}
  let q := Ideal.Quotient.mk J
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (p.map q)).principal
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  have eq : p.map q = (Ideal.span {b}).map q := by rwa [Ideal.map_span, Set.image_singleton]
  rw [Ideal.map_eq_iff_sup_ker_eq_of_surjective q Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, sup_eq_left.mpr (show J ≤ p from
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem))] at eq
  exact ⟨b, by rw [Ideal.span_insert, sup_comm]; exact eq⟩

theorem chart_parameters (gen : maximalIdeal R = Ideal.span {x, y})
    (p : PrimeSpectrum (Chart x)) (mem : algebraMap R (Chart x) x ∈ p.asIdeal) :
    let A := Localization.AtPrime p.asIdeal
    ∃ u v : A, maximalIdeal A = Ideal.span {u, v} := by
  obtain ⟨t, rel, mono⟩ := chart_generator gen
  have := fibre_pid gen rel mono
  obtain ⟨z, hz⟩ := two_of_pid p.asIdeal mem
  let A := Localization.AtPrime p.asIdeal
  let f := algebraMap (Chart x) A
  refine ⟨f (algebraMap R (Chart x) x), f z, ?_⟩
  have eq := IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal A
  have he := congrArg (Ideal.map f) hz
  rw [Ideal.map_span, Set.image_pair] at he
  exact eq.symm.trans he

theorem chart_noetherian [IsNoetherianRing R] (gen : maximalIdeal R = Ideal.span {x, y}) :
    IsNoetherianRing (Chart x) := by
  obtain ⟨t, -, mono⟩ := chart_generator gen
  have : Algebra.FiniteType R (Chart x) := ⟨⟨{t}, by simpa using mono⟩⟩
  exact Algebra.FiniteType.isNoetherianRing R _

end Surfaces.Eff.QuadraticTransform
