/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Generators
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Nakayama

/-! # Height-one generators over discrete valuation rings -/

public section
noncomputable section

namespace Surfaces.Red.Canonical

open IsLocalRing Module
open IsDiscreteValuationRing hiding maximalIdeal

universe u

variable (A B : Type u) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [IsDiscreteValuationRing A] [IsDiscreteValuationRing B] [Algebra A B]
  [IsLocalHom (algebraMap A B)] [Module.Finite A B] [FaithfulSMul A B]

theorem degree : ∃ e : ℕ, (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e ∧
    e * finrank (ResidueField A) (ResidueField B) = finrank A B := by
  classical
  have nz := Ideal.map_ne_bot_of_ne_bot (S := B) (not_a_field A)
  obtain ⟨π, irr⟩ := exists_irreducible B
  obtain ⟨e, eq⟩ := ideal_eq_span_pow_irreducible nz irr
  rw [← Ideal.span_singleton_pow, ← irr.maximalIdeal_eq] at eq
  refine ⟨e, eq, ?_⟩
  let P := (maximalIdeal A).primesOver B
  have he : P = {maximalIdeal B} := primesOver_eq B (not_a_field A)
  let : Unique P := ⟨⟨⟨maximalIdeal B, he.symm ▸ Set.mem_singleton _⟩⟩,
    fun q ↦ Subtype.ext (show q.val ∈ ({maximalIdeal B} : Set (Ideal B)) from he ▸ q.property)⟩
  have := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (FaithfulSMul.algebraMap_injective A B)
  have h := Ideal.sum_ramification_inertia_eq_finrank (maximalIdeal A) B
  rw [Fintype.sum_unique] at h
  change (maximalIdeal B).ramificationIdx A * (maximalIdeal B).inertiaDeg A = _ at h
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ nz, eq,
    multiplicity_pow_self_of_prime (Ideal.prime_of_isPrime (not_a_field B) inferInstance),
    Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal A)] at h
  exact h

variable {A B}

omit [FaithfulSMul A B] [Module.Finite A B] in
theorem residue_lift {S : Subalgebra A B} {T : Set B} (inc : T ⊆ S)
    (gen : Algebra.adjoin (ResidueField A) (residue B '' T) = ⊤) (b : B) :
    ∃ s ∈ S, residue B s = residue B b := by
  have mem : residue B b ∈ Algebra.adjoin (ResidueField A) (residue B '' T) := by
    rw [gen]; trivial
  generalize residue B b = z at mem ⊢
  induction mem using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, inc hx, rfl⟩
  | algebraMap a =>
    obtain ⟨r, rfl⟩ := residue_surjective a
    exact ⟨_, S.algebraMap_mem r, (ResidueField.algebraMap_residue _).symm⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact ⟨_, S.add_mem hx hy, map_add _ _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact ⟨_, S.mul_mem hx hy, map_mul _ _ _⟩

omit [FaithfulSMul A B] [IsLocalHom (algebraMap A B)] in
theorem lift_generators {S : Subalgebra A B} {e : ℕ}
    (eq : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e)
    (res : ∀ b : B, ∃ s ∈ S, residue B s = residue B b)
    (unif : 1 < e → ∃ π ∈ S, Irreducible π) : S = ⊤ := by
  have lift (n : ℕ) (le : n ≤ e) (b : B) : ∃ s ∈ S, b - s ∈ maximalIdeal B ^ n := by
    induction n generalizing b with
    | zero => exact ⟨0, S.zero_mem, by simp⟩
    | succ n ih =>
      obtain ⟨s, hs, h⟩ := res b
      have mem : b - s ∈ maximalIdeal B := (residue_eq_zero_iff _).mp (by rw [map_sub, h, sub_self])
      by_cases hn : n = 0
      · exact ⟨s, hs, by simpa [hn]⟩
      obtain ⟨π, hπ, irr⟩ := unif (by omega)
      rw [irr.maximalIdeal_eq, Ideal.mem_span_singleton] at mem
      obtain ⟨r, hr⟩ := mem
      obtain ⟨t, ht, hrt⟩ := ih (by omega) r
      refine ⟨s + π * t, S.add_mem hs (S.mul_mem hπ ht), ?_⟩
      rw [← sub_sub, hr, ← mul_sub, pow_succ']
      exact Ideal.mul_mem_mul
        (irr.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton π)) hrt
  refine eq_top_iff.mpr <| Submodule.le_of_le_smul_of_le_jacobson
    (Module.finite_def.mp inferInstance) (ringJacobson_eq_maximalIdeal A).ge
    (?_ : ⊤ ≤ S.toSubmodule ⊔ maximalIdeal A • ⊤)
  intro b _
  obtain ⟨s, hs, h⟩ := lift e le_rfl b
  rw [Ideal.smul_top_eq_map, eq]
  exact Submodule.mem_sup.mpr ⟨s, hs, b - s, h, add_sub_cancel _ _⟩

/-- Lift residue generators and, exactly when ramified, add a uniformizer. -/
theorem dvr_generators {n p : ℕ} [ExpChar A p] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap A B)) (dim : finrank A B = p ^ n) :
    ∃ x : Fin n → B, Algebra.adjoin A (Set.range x) = ⊤ := by
  classical
  have : ExpChar (ResidueField A) p := by
    cases ‹ExpChar A p› with
    | zero => omega
    | prime h =>
      have : CharP (ResidueField A) p := (CharP.charP_iff_prime_eq_zero h).mpr
        (by rw [← map_natCast (residue A), CharP.cast_eq_zero A p, map_zero])
      exact ExpChar.prime h
  have hr : Frobenius.HeightOne p (algebraMap (ResidueField A) (ResidueField B)) := by
    intro z
    obtain ⟨b, rfl⟩ := residue_surjective z
    obtain ⟨a, ha⟩ := ht b
    exact ⟨residue A a, by rw [ResidueField.algebraMap_residue, ha, map_pow]⟩
  obtain ⟨e, eq, deg⟩ := degree A B
  rw [dim] at deg
  have pos : 0 < e := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, zero_mul] at deg
    exact (pow_ne_zero n (by omega : p ≠ 0)) deg.symm
  have lift (m : ℕ) (bound : finrank (ResidueField A) (ResidueField B) ≤ p ^ m) :
      ∃ y : Fin m → B, Algebra.adjoin (ResidueField A) (residue B '' Set.range y) = ⊤ := by
    obtain ⟨x, _, gen⟩ := generators hp hr bound Set.univ_nonempty (by simp)
    choose y hy using fun i ↦ residue_surjective (x i)
    refine ⟨y, ?_⟩
    rw [← Set.range_comp, show residue B ∘ y = x from funext hy,
      ← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z), gen]
    rfl
  by_cases h : 1 < e
  · have := inseparable hr
    obtain ⟨m, hm⟩ := IsPurelyInseparable.finrank_eq_pow (ResidueField A) (ResidueField B) p
    have lt : m < n := by
      apply (Nat.pow_lt_pow_iff_right hp).mp
      rw [← deg, hm]
      exact lt_mul_of_one_lt_left (pow_pos (by omega) _) h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨y, gen⟩ := lift n (hm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    obtain ⟨π, irr⟩ := exists_irreducible B
    refine ⟨Fin.cons π y, ?_⟩
    rw [Fin.range_cons]
    exact lift_generators eq
      (residue_lift (fun z hz ↦ Algebra.subset_adjoin (Set.mem_insert_of_mem π hz)) gen)
      (fun _ ↦ ⟨π, Algebra.subset_adjoin (Set.mem_insert _ _), irr⟩)
  · obtain ⟨y, gen⟩ := lift n (by simpa [show e = 1 by omega] using deg.le)
    exact ⟨y, lift_generators eq (residue_lift Algebra.subset_adjoin gen) (fun he ↦ (h he).elim)⟩

end Surfaces.Red.Canonical
