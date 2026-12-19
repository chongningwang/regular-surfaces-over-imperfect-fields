/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Monic

/-! # Packing bounded factors into a polynomial family -/

public section
noncomputable section

open Polynomial

namespace Surfaces.Red.Kummer

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

lemma swap_coeff (p : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap p).coeff j).coeff i = (p.coeff i).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hj : j = m <;> by_cases hi : i = n <;>
        simp [coeff_monomial, hj, hi]

lemma swap_map (p : R[X][X]) (f : R →+* S) :
    Bivariate.swap (p.map (mapRingHom f)) = (Bivariate.swap p).map (mapRingHom f) := by
  ext i j
  rw [swap_coeff, coeff_map, coeff_map]
  change ((p.coeff j).map f).coeff i = ((Bivariate.swap p).coeff i |>.map f).coeff j
  rw [coeff_map, coeff_map, swap_coeff]

lemma factor_bound {S : Type u} [CommRing S] [IsDomain S] {P : R[X][X]} (mon : P.Monic)
    (f : R →+* S) {g : S[X][X]} (dvd : g ∣ P.map (mapRingHom f)) (n : ℕ) :
    (g.coeff n).natDegree ≤ (Bivariate.swap P).natDegree := by
  have hd := map_dvd Bivariate.swap dvd
  rw [swap_map] at hd
  have le := (natDegree_le_of_dvd hd (by
    rw [← swap_map, EmbeddingLike.map_ne_zero_iff]
    exact (mon.map _).ne_zero)).trans natDegree_map_le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [← swap_coeff, coeff_eq_zero_of_natDegree_lt (le.trans_lt hi), coeff_zero]

variable {ι : Type u}

lemma pack_coeffs (p : ι → R[X]) (d : ℕ) (hd : ∀ i, (p i).natDegree ≤ d) :
    ∃ q : (ι → R)[X], ∀ i, q.map (Pi.evalRingHom _ i) = p i := by
  refine ⟨∑ n ∈ Finset.range (d + 1), monomial n (fun i ↦ (p i).coeff n), fun i ↦ ?_⟩
  ext n
  rw [coeff_map, finsetSum_coeff, Finset.sum_eq_single n]
  · rw [coeff_monomial_same]
    rfl
  · intro m _ hm
    exact coeff_monomial_of_ne _ hm.symm
  · intro hn
    rw [Finset.mem_range] at hn
    rw [coeff_monomial_same]
    funext j
    exact coeff_eq_zero_of_natDegree_lt ((hd j).trans_lt (show d < n by omega))

abbrev pointMap (R : Type u) [CommRing R] (i : ι) : (ι → R)[X] →+* R[X] :=
  mapRingHom (Pi.evalRingHom _ i)

lemma point_ext {p q : (ι → R)[X]} (h : ∀ i, pointMap R i p = pointMap R i q) : p = q := by
  ext n i
  have eq : p.map (Pi.evalRingHom _ i) = q.map (Pi.evalRingHom _ i) := h i
  have he := congrArg (fun z : R[X] ↦ z.coeff n) eq
  simp only [coeff_map] at he
  exact he

lemma pack_monic [Nontrivial R] [Nonempty ι] (p : ι → R[X][X]) (d b : ℕ)
    (hd : ∀ i, (p i).natDegree = d) (hm : ∀ i, (p i).Monic)
    (hb : ∀ i n, ((p i).coeff n).natDegree ≤ b) :
    ∃ q : (ι → R)[X][X], q.Monic ∧ q.natDegree = d ∧ ∀ i, q.map (pointMap R i) = p i := by
  choose c hc using fun n ↦ pack_coeffs (fun i ↦ (p i).coeff n) b (fun i ↦ hb i n)
  let q := ∑ n ∈ Finset.range (d + 1), monomial n (c n)
  have ev (i : ι) : q.map (pointMap R i) = p i := by
    ext n : 2
    rw [coeff_map]
    by_cases hn : n ≤ d
    · unfold q
      rw [finsetSum_coeff, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))
        (fun m _ h ↦ coeff_monomial_of_ne _ h.symm), coeff_monomial_same]
      exact hc n i
    · have : q.coeff n = 0 := by
        unfold q
        rw [finsetSum_coeff]
        exact Finset.sum_eq_zero fun m h ↦ coeff_monomial_of_ne _ (by
          rw [Finset.mem_range] at h; omega)
      rw [this, map_zero, coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega)]
  have le : q.natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    apply point_ext
    intro i
    rw [← coeff_map, ev, coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact hn), map_zero]
  have eq : q.coeff d = 1 := by
    apply point_ext
    intro i
    rw [← coeff_map, ev, map_one, ← hd i]
    exact (hm i).coeff_natDegree
  exact ⟨q, monic_of_natDegree_le_of_coeff_eq_one d le eq,
    natDegree_eq_of_le_of_coeff_ne_zero le (by rw [eq]; exact one_ne_zero), ev⟩

/-- A proper monic factorization with prescribed first degree. -/
@[expose] def FactorAt (p : R[X][X]) (d : ℕ) : Prop :=
  ∃ g h : R[X][X], g.Monic ∧ h.Monic ∧ g * h = p ∧ g.natDegree = d ∧
    g.natDegree ≠ 0 ∧ h.natDegree ≠ 0

lemma FactorAt.map [Nontrivial S] {p : R[X][X]} {d : ℕ} (h : FactorAt p d)
    (f : R →+* S) : FactorAt (p.map (mapRingHom f)) d := by
  obtain ⟨g, h, mg, mh, rfl, rfl, ng, nh⟩ := h
  refine ⟨_, _, mg.map _, mh.map _, (Polynomial.map_mul _).symm, mg.natDegree_map _, ?_, ?_⟩
  · rwa [mg.natDegree_map]
  · rwa [mh.natDegree_map]

theorem pack_factors [Nonempty ι] {k : Type u} [Field k] {P : R[X][X]} (mon : P.Monic)
    (f : R →+* (ι → k)) (d : ℕ)
    (bad : ∀ i, FactorAt (P.map (mapRingHom ((Pi.evalRingHom _ i).comp f))) d) :
    FactorAt (P.map (mapRingHom f)) d := by
  unfold FactorAt at bad
  choose g h mg mh prod deg ng nh using bad
  have deg' (i : ι) : (h i).natDegree = P.natDegree - d := by
    have e := (mg i).natDegree_mul (mh i)
    rw [prod, mon.natDegree_map, deg] at e
    omega
  obtain ⟨G, mG, dG, evG⟩ := pack_monic g d _ deg mg fun i ↦
    factor_bound mon _ (dvd_of_mul_right_eq _ (prod i))
  obtain ⟨H, mH, dH, evH⟩ := pack_monic h _ _ deg' mh fun i ↦
    factor_bound mon _ (dvd_of_mul_left_eq _ (prod i))
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨G, H, mG, mH, ?_, dG, by rw [dG, ← deg i]; exact ng i,
    by rw [dH, ← deg' i]; exact nh i⟩
  ext n : 2
  apply point_ext
  intro a
  rw [← coeff_map, ← coeff_map, Polynomial.map_mul, evG, evH, prod, map_map,
    mapRingHom_comp]

def factorScalars (p : S[X][X]) : Set S := ⋃ q ∈ p.coeffs, (q.coeffs : Set S)

lemma factorScalars_finite (p : S[X][X]) : (factorScalars p).Finite :=
  p.coeffs.finite_toSet.biUnion fun q _ ↦ q.coeffs.finite_toSet

lemma lift_scalars (p : S[X][X]) (j : R →+* S) (inc : factorScalars p ⊆ Set.range j) :
    ∃ g : R[X][X], g.map (mapRingHom j) = p := by
  apply (mem_lifts _).mp
  apply (lifts_iff_coeffs_subset_range _).mpr
  intro q hq
  apply (mem_lifts (f := j) _).mp
  exact (lifts_iff_coeffs_subset_range _).mpr fun x hx ↦
    inc (Set.mem_iUnion₂.mpr ⟨q, hq, hx⟩)

/-- A factorization over an arbitrary algebra already occurs in a subalgebra
of finite type, with both degrees unchanged. -/
theorem FactorAt.finiteType [Algebra R S] {p : R[X][X]} {d : ℕ}
    (bad : FactorAt (p.map (mapRingHom (algebraMap R S))) d) :
    ∃ A : Subalgebra R S, Algebra.FiniteType R A ∧
      FactorAt (p.map (mapRingHom (algebraMap R A))) d := by
  obtain ⟨g, h, mg, mh, he, hd, ng, nh⟩ := bad
  let A := Algebra.adjoin R (factorScalars g ∪ factorScalars h)
  let j := A.val.toRingHom
  have inc : factorScalars g ∪ factorScalars h ⊆ Set.range j :=
    fun x hx ↦ ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩
  obtain ⟨G, hG⟩ := lift_scalars g j fun _ hx ↦ inc (.inl hx)
  obtain ⟨H, hH⟩ := lift_scalars h j fun _ hx ↦ inc (.inr hx)
  rw [← hG] at mg he hd ng
  rw [← hH] at mh he nh
  have inj : Function.Injective (mapRingHom j) := Polynomial.map_injective j Subtype.val_injective
  have ft := Algebra.FiniteType.adjoin_of_finite (R := R)
    ((factorScalars_finite g).union (factorScalars_finite h))
  refine ⟨A, ft,
    G, H, inj.monic_map_iff.mpr mg, inj.monic_map_iff.mpr mh, ?_, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective _ inj
    rw [Polynomial.map_mul, he, map_map, mapRingHom_comp]
    rfl
  · rwa [natDegree_map_eq_of_injective inj] at hd
  · rwa [natDegree_map_eq_of_injective inj] at ng
  · rwa [natDegree_map_eq_of_injective inj] at nh

end Surfaces.Red.Kummer
