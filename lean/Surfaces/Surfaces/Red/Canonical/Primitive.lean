/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Diagonal

/-! # The integral lattice of the top product -/

public section
noncomputable section

namespace Surfaces.Red.Canonical

variable {L R ι : Type*} [Field L] [CommRing R] [Algebra L R] [Fintype ι] {p : ℕ}

@[expose] def mon (x : ι → R) (a : ι → Fin p) := ∏ i, x i ^ (a i).val

/-- Multiplication by the complementary monomial isolates a minimal nonzero term. -/
theorem independent (x : ι → R) (nil : ∀ i, x i ^ p = 0) (nz : volume p x ≠ 0) :
    LinearIndependent L (mon (p := p) x) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c eq j
  by_contra hj
  obtain ⟨a, ha, low⟩ := (Set.toFinite {a | c a ≠ 0}).exists_minimal ⟨j, hj⟩
  let y := ∏ i, x i ^ (p - 1 - (a i).val)
  have prod : mon x a * y = volume p x := by
    rw [volume, mon, show y = _ from rfl, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have h := congrArg (· * y) eq
  rw [zero_mul, Finset.sum_mul, Finset.sum_eq_single a] at h
  · rw [smul_mul_assoc, prod] at h
    exact (smul_ne_zero ha nz) h
  · intro b _ ne
    by_cases hb : c b = 0
    · simp [hb]
    have no : ¬ b ≤ a := fun h ↦ ne (le_antisymm h (low hb h))
    obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, b i ≤ a i from no)
    rw [smul_mul_assoc, mon, show y = _ from rfl, ← Finset.prod_mul_distrib,
      Finset.prod_eq_zero (Finset.mem_univ i), smul_zero]
    rw [← pow_add]
    exact pow_eq_zero_of_le (by omega) (nil i)
  · simp

theorem span_powers {A : Type*} [CommRing A] [Algebra A R]
    (x : ι → R) (hp : 1 < p) (pow : ∀ i, ∃ a, algebraMap A R a = x i ^ p)
    {z : R} (mem : z ∈ Algebra.adjoin A (Set.range x)) :
    z ∈ Submodule.span A (Set.range (mon (p := p) x)) := by
  classical
  let U := Submodule.span A (Set.range (mon (p := p) x))
  have inc (a : ι → Fin p) : mon x a ∈ U := Submodule.subset_span (Set.mem_range_self a)
  induction mem using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨i, rfl⟩ := hr
    simpa [mon, apply_ite (fun a : Fin p ↦ a.val), eq_comm, ite_pow, pow_ite] using
      inc (fun j ↦ if j = i then ⟨1, hp⟩ else ⟨0, by omega⟩)
  | algebraMap a =>
    simpa [mon, Algebra.smul_def] using U.smul_mem a (inc fun _ ↦ ⟨0, by omega⟩)
  | add a b _ _ ha hb => exact U.add_mem ha hb
  | mul a b aa bb ha hb =>
    clear aa bb
    induction ha, hb using Submodule.span_induction₂ with
    | zero_left | zero_right => simp
    | add_left a b c _ _ _ ha hb => rw [add_mul]; exact U.add_mem ha hb
    | add_right a b c _ _ _ ha hb => rw [mul_add]; exact U.add_mem ha hb
    | smul_left r a b _ _ h => rw [smul_mul_assoc]; exact U.smul_mem r h
    | smul_right r a b _ _ h => rw [mul_smul_comm]; exact U.smul_mem r h
    | mem_mem a b ha hb =>
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      rw [mon, mon, ← Finset.prod_mul_distrib]
      simp only [← pow_add]
      choose f hf using pow
      let n (i) := (u i).val + (v i).val
      let r (i) : Fin p := ⟨n i % p, Nat.mod_lt _ (by omega)⟩
      have e (i) : x i ^ n i = algebraMap A R (f i ^ (n i / p)) * x i ^ (r i).val := by
        rw [map_pow, hf, ← pow_mul, ← pow_add, Nat.div_add_mod]
      change ∏ i, x i ^ n i ∈ U
      simp_rw [e]
      rw [Finset.prod_mul_distrib, ← map_prod, ← Algebra.smul_def]
      exact U.smul_mem _ (inc r)

theorem span_monomials {A : Type*} [CommRing A] [Algebra A R]
    (x : ι → R) (hp : 1 < p) (nil : ∀ i, x i ^ p = 0)
    {z : R} (mem : z ∈ Algebra.adjoin A (Set.range x)) :
    z ∈ Submodule.span A (Set.range (mon (p := p) x)) :=
  span_powers x hp (fun i ↦ ⟨0, by rw [nil, map_zero]⟩) mem

theorem primitive (B : Subring L) (x : ι → R) (hp : 1 < p)
    (nil : ∀ i, x i ^ p = 0) (nz : volume p x ≠ 0) (a : L)
    (mem : a • volume p x ∈ Algebra.adjoin B (Set.range x)) : a ∈ B := by
  classical
  obtain ⟨c, eq⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp (span_monomials x hp nil mem)
  let t : ι → Fin p := fun _ ↦ ⟨p - 1, by omega⟩
  have e : ∑ i, (c i : L) • mon x i =
      ∑ i, (if i = t then a else (0 : L)) • mon x i := by
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact eq
  have h := Fintype.linearIndependent_iffₛ.mp (independent (L := L) x nil nz) _ _ e t
  rw [ite_eq_left rfl] at h
  exact h ▸ (c t).property

open scoped TensorProduct

variable (E : Type*) [Field E] [Algebra E L]

/-- The image of the integral tensor square in the rational tensor square. -/
@[expose] def lattice (B : Subring L) := Algebra.adjoin B (diff E '' (B : Set L))

variable {E}

omit [Fintype ι] in
theorem lattice_eq {B : Subring L} {x : ι → L} (gen : Generates E B x) :
    lattice E B = Algebra.adjoin B (Set.range (diff E ∘ x)) := by
  let U := Algebra.adjoin B (Set.range (diff E ∘ x))
  have reg : ∀ z ∈ B, diff E z ∈ U := by
    intro z hz
    rw [← gen] at hz
    induction hz using Subring.closure_induction with
    | mem a ha =>
      rcases ha with ⟨_, r, rfl⟩ | ⟨i, rfl⟩
      · have eq := TensorProduct.smul_tmul (R := E) r (1 : L) (1 : L)
        simp [Algebra.smul_def] at eq
        simp [diff, eq]
      · exact Algebra.subset_adjoin (Set.mem_range_self i)
    | zero => simp [diff]
    | one => simp [diff]
    | add a b _ _ ha hb =>
      simpa only [diff, TensorProduct.tmul_add, TensorProduct.add_tmul, add_sub_add_comm] using
        U.add_mem ha hb
    | neg a _ ha =>
      rw [show diff E (-a) = -diff E a by
        rw [diff, diff, TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_sub_neg,
          neg_sub]]
      exact U.neg_mem ha
    | mul a b ha hb ea eb =>
      rw [gen] at ha hb
      have eq : diff E (a * b) =
          diff E a * diff E b + a • diff E b + b • diff E a := by
        simp only [diff, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one, sub_mul,
          mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm b a]
        abel
      rw [eq]
      exact U.add_mem (U.add_mem (U.mul_mem ea eb) (U.smul_mem eb (⟨a, ha⟩ : B)))
        (U.smul_mem ea (⟨b, hb⟩ : B))
  apply le_antisymm
  · exact Algebra.adjoin_le fun _ ⟨z, hz, eq⟩ ↦ eq ▸ reg z hz
  apply Algebra.adjoin_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨x i, gen ▸ Subring.subset_closure (Or.inr (Set.mem_range_self i)), rfl⟩

theorem lattice_iff [ExpChar L p] (hp : 1 < p) (ht : Frobenius.HeightOne p (algebraMap E L))
    {B : Subring L} {x : ι → L} (gen : Generates E B x) (nz : top E p x ≠ 0) (a : L) :
    a • top E p x ∈ lattice E B ↔ a ∈ B := by
  rw [lattice_eq gen]
  constructor
  · exact primitive B (diff E ∘ x) hp (fun i ↦ diff_nil E ht (x i)) nz a
  intro ha
  let U := Algebra.adjoin B (Set.range (diff E ∘ x))
  have mem : top E p x ∈ U := by
    unfold top volume
    apply U.prod_mem
    intro i _
    exact U.pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _
  exact U.smul_mem mem (⟨a, ha⟩ : B)

end Surfaces.Red.Canonical
