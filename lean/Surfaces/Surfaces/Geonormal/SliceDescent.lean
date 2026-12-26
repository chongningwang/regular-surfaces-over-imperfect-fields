/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.FirstGradedPiece
import all Surfaces.Geonormal.FirstGradedPiece
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import TauCeti.RingTheory.AdicCompletion.Algebra

/-! # Descent of the finite quotients in Theorem 8.3 -/

public section
noncomputable section

namespace Surfaces.Geonormal.Taylor

open IsLocalRing MvPowerSeries

variable {K R ι : Type*} [Field K] [CommRing R] [Algebra K R] [IsLocalRing R]
  [IsNoetherianRing R] [Finite ι]

/-- Chosen generators in the local ring, compatible with the completed presentation. -/
structure Slice (K R ι : Type*) [Field K] [CommRing R] [Algebra K R] [IsLocalRing R]
    (n : ℕ) where
  φ : Ambient ι K →ₐ[K] Hat R
  onto : Function.Surjective φ
  ker : RingHom.ker φ ≤ cut n ^ 2
  v : Unit ⊕ ι → R
  lifts : ∀ i, algebraMap R (Hat R) (v i) = φ (gen n i)

namespace Slice

variable {n : ℕ} (s : Slice K R ι n)

def J := Ideal.span (Set.range s.v)

omit [IsNoetherianRing R] [Finite ι] in
theorem extend : s.J.map (algebraMap R (Hat R)) = sliceIdeal s.φ n := by
  unfold J sliceIdeal cut
  rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
  exact congrArg (fun v ↦ Ideal.span (Set.range v)) (funext s.lifts)

omit [Finite ι] in
theorem contract (k : ℕ) :
    (sliceIdeal s.φ n ^ k).comap (algebraMap R (Hat R)) = s.J ^ k := by
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := R) (B := Hat R)
  rw [← s.extend, ← Ideal.map_pow, Ideal.comap_map_eq_self_of_faithfullyFlat]

theorem approx (k : ℕ) (a : Hat R) :
    ∃ b : R, a - algebraMap R (Hat R) b ∈ sliceIdeal s.φ n ^ k := by
  obtain ⟨d, hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (cut_radical (ι := ι) (K := K) n) (maximalIdeal _).fg_of_isNoetherianRing
  have le := Ideal.map_mono (f := s.φ) hd
  rw [Ideal.map_pow] at le
  have e : Ideal.map s.φ (maximalIdeal _) = maximalIdeal (Hat R) :=
    map_maximalIdeal_of_surjective s.φ.toRingHom s.onto
  rw [e] at le
  obtain ⟨b, hb⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (maximalIdeal R).fg_of_isNoetherianRing (d * k) a
  rw [Ideal.map_pow, ← AdicCompletion.maximalIdeal_eq_map, pow_mul] at hb
  exact ⟨b, Ideal.pow_right_mono le k hb⟩

/-- Completion changes none of the quotients by powers of J. -/
def quotient (k : ℕ) : (R ⧸ s.J ^ k) ≃ₐ[K] Hat R ⧸ sliceIdeal s.φ n ^ k := by
  let f := (Ideal.Quotient.mkₐ K (sliceIdeal s.φ n ^ k)).comp (IsScalarTower.toAlgHom K R (Hat R))
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨b, hb⟩ := s.approx k a
    exact ⟨b, (Ideal.Quotient.eq.mpr hb).symm⟩
  have eq : s.J ^ k = RingHom.ker f := by
    ext a
    rw [← s.contract k, Ideal.mem_comap, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  exact (Ideal.quotientEquivAlgOfEq K eq).trans (Ideal.quotientKerAlgEquivOfSurjective onto)

def truncated : (R ⧸ s.J) ≃ₐ[K] Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ n} :=
  (Ideal.quotientEquivAlgOfEq K (pow_one s.J).symm).trans ((s.quotient 1).trans
    ((Ideal.quotientEquivAlgOfEq K (pow_one _)).trans (sliceEquiv s.φ n s.onto s.ker)))

theorem finrank : Module.finrank K (R ⧸ s.J) = n := by
  rw [s.truncated.toLinearEquiv.finrank_eq, finrank_quotient_span_eq_natDegree,
    Polynomial.natDegree_X_pow]

theorem linear_relation [Fintype ι] (b : Unit ⊕ ι → R)
    (h : ∑ i, b i * s.v i ∈ s.J ^ 2) (i : Unit ⊕ ι) : b i ∈ s.J := by
  let j := algebraMap R (Hat R)
  obtain ⟨a, ha⟩ := s.onto.comp_left (j ∘ b)
  have e (i) : s.φ (a i) = j (b i) := congrFun ha i
  rw [← s.contract 2, Ideal.mem_comap, map_sum] at h
  have rel : s.φ (∑ i, a i * gen n i) ∈ sliceIdeal s.φ n ^ 2 := by
    simp only [map_sum, map_mul, e, ← s.lifts]
    simpa only [j, map_mul] using h
  have mem := coefficients_mem n a ((pullback s.φ n s.onto s.ker le_rfl).mp rel) i
  have img : j (b i) ∈ sliceIdeal s.φ n := e i ▸ Ideal.mem_map_of_mem s.φ mem
  have one := s.contract 1
  simp only [pow_one] at one
  rw [← one]
  exact img

def generator (i : Unit ⊕ ι) : s.J := ⟨s.v i, Ideal.subset_span ⟨i, rfl⟩⟩

/-- A basis of J/J² over R/J in the original ring. -/
def basis : Module.Basis (Unit ⊕ ι) (R ⧸ s.J) s.J.Cotangent := by
  classical
  letI := Fintype.ofFinite ι
  refine Module.Basis.mk (v := fun i ↦ s.J.toCotangent (s.generator i)) ?_
    (Ideal.span_range_toCotangent_eq_top (f := s.generator) rfl).ge
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left g
  simp only [Function.comp_apply, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul,
    ← map_smul, ← map_sum, Ideal.toCotangent_eq_zero, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, smul_eq_mul] at hg
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (s.linear_relation b hg i)

theorem basis_apply (i : Unit ⊕ ι) : s.basis i = s.J.toCotangent (s.generator i) := by
  unfold basis
  exact Module.Basis.mk_apply _ _ _

end Slice

/-- The ideal used in the length count. Its quotient and conormal module are
computed by Slice.truncated and Slice.basis. The last equality retains the
defining equations modulo the cube for the degree-two calculation. -/
theorem local_slice [IsDomain R] {p c : ℕ} [CharP K p] (hp : p.Prime)
    (D : Derivation K R R) {t : R}
    (res : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (ht : t ∈ maximalIdeal R) (hit : D t = 1)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = c + 2)
    (ci : CompleteIntersection K R c) :
    ∃ (s : Slice K R (Fin (c + 1)) (2 * (p / 6))) (f : Fin c → MvPowerSeries (Fin (c + 1)) K),
      s.v (.inl ()) = t ^ (2 * (p / 6)) ∧ (∀ i, f i ∈ maximalIdeal _ ^ 2) ∧
      RingHom.ker s.φ ⊔ cut (2 * (p / 6)) ^ 3 =
        Ideal.span (Set.range (includeFiber ∘ f)) ⊔ cut (2 * (p / 6)) ^ 3 := by
  obtain ⟨y, φ, f, h, hs, param, vars, order, eq⟩ :=
    local_equations_with_variables hp D res ht hit dim emb ci
  let n := 2 * (p / 6)
  have bound : 3 * n ≤ p := by unfold n; omega
  let v : Unit ⊕ Fin (c + 1) → R := Sum.elim (fun _ ↦ t ^ n) y
  have lifts (i) : algebraMap R (Hat R) (v i) = φ (gen n i) := by
    cases i with
    | inl u =>
      change algebraMap R (Hat R) (t ^ n) = φ (parameter ^ n)
      rw [map_pow, map_pow, param]
    | inr j => exact (vars j).symm
  exact ⟨⟨φ, hs, kernel_mem_square φ n bound f h order eq, v, lifts⟩, f, rfl, order,
    equations_mod_cube φ n bound f h eq⟩

end Surfaces.Geonormal.Taylor
