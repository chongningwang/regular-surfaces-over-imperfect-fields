/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ContractedComponents

/-! # Comparing the two rank counts in Proposition 7.5 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k}
  {t : PointSequence A B} {D : SchemeWeilDivisor A.X}
  {R : RuledModel A.regular} {S P : SchemeWeilDivisor B.X}

open Modification TauCeti.AlgebraicGeometry.LineBundleClass

variable {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
  {μ : A.X ⟶ Z} [IsModification μ] {l : Type u} [Field l]
  (q : Z ⟶ Spec (.of l)) [LocallyOfFiniteType q]
  (cart : Exceptional.CartierMultiples Z)

/-- Numerical rank one on the target, tested after pullback to the resolution. -/
@[expose] def PullbackRankOne (μ : A.X ⟶ Z) (R : RuledModel A.regular) : Prop :=
  ∀ (L : LineBundleClass Z) (V : SchemeWeilDivisor A.X), A.regular.line V = pullback μ L →
    ∃ a b : ℤ, a ≠ 0 ∧ ∀ W, a * A.regular.pairing V W = b * A.regular.pairing R.H W

variable (rho : PullbackRankOne μ R)

include q cart rho in
/-- A divisor orthogonal to H and the exceptional primes is numerically trivial.
Take a Cartier multiple of each prime downstairs and remove the exceptional part. -/
theorem numericalZero (hz : A.regular.pairing R.H D = 0)
    (he : ∀ i : CodimensionOnePoint A.X, IsClosed {μ (i : A.X)} → row A.regular i D = 0)
    (W : SchemeWeilDivisor A.X) : A.regular.pairing W D = 0 := by
  have := A.regular.integral
  have := A.regular.proper
  have := A.regular.regularScheme
  have := isNoetherian_of_finiteType (A.X ↘ Spec (.of k))
  have zero (U : SchemeWeilDivisor A.X) (miss : ∀ j, U (strictPrime μ j) = 0) :
      A.regular.pairing U D = 0 := by
    rw [expand_left]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have cl := closed_of_not_strict μ q A.regular.dimension i (by
      rintro ⟨j, rfl⟩
      exact Finsupp.mem_support_iff.mp hi (miss j))
    rw [he i cl, mul_zero]
  rw [expand_left]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  suffices row A.regular i D = 0 by rw [this, mul_zero]
  by_cases h : i ∈ Set.range (strictPrime μ)
  · obtain ⟨j, rfl⟩ := h
    obtain ⟨n, Q, pos, eq⟩ := cart j
    obtain ⟨U, miss, rep⟩ := exceptional_part μ A.regular Q
    obtain ⟨a, b, ne, test⟩ := rho _ _ rep
    have v := test D
    have single : strict μ (Finsupp.single j 1) = Finsupp.single (strictPrime μ j) 1 :=
      by
        refine Finsupp.ext fun i ↦ ?_
        by_cases hi : i ∈ Set.range (strictPrime μ)
        · obtain ⟨a, rfl⟩ := hi
          rw [strict_coeff]
          by_cases e : a = j
          · subst a
            rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
          rw [Finsupp.single_eq_of_ne e, Finsupp.single_eq_of_ne ((strictPrime μ).injective.ne e)]
        rw [strict_zero _ _ _ hi, Finsupp.single_eq_of_ne (fun e ↦ hi ⟨j, e.symm⟩)]
    rw [hz, mul_zero, eq, map_nsmul, single, map_add, LinearMap.add_apply, zero U miss,
      add_zero, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at v
    exact (mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_left ne)).resolve_left
      (by exact_mod_cast pos.ne')
  exact he i (closed_of_not_strict μ q A.regular.dimension i h)

variable (g : BaseInputs t R S P) {E : Finset (CodimensionOnePoint A.X)}
  (cover : ∀ i : CodimensionOnePoint A.X, IsClosed {μ (i : A.X)} →
    i ∈ E ∨ R.A = Finsupp.single i 1)
  {M : LineBundleClass Z} (rep : A.regular.line R.H = pullback μ M)

include q cart rho g cover rep in
/-- Intersections with the vertical exceptional primes detect a combination of
total transforms. Project off H first, then use the fibre to recover its coefficient. -/
theorem detects (ha : A.regular.pairing R.A D = 0) (hf : A.regular.pairing R.F D = 0)
    (he : ∀ i ∈ E, row A.regular i D = 0) (W : SchemeWeilDivisor A.X) :
    A.regular.pairing W D = 0 := by
  let d := A.regular.pairing R.H R.H
  let c := A.regular.pairing R.H D
  let V := d • D - c • R.H
  have hz : A.regular.pairing R.H V = 0 := by
    simp only [V, map_sub, map_smul, smul_eq_mul, d, c, mul_comm, sub_self]
  have hv (i : CodimensionOnePoint A.X) (hi : IsClosed {μ (i : A.X)}) :
      row A.regular i V = 0 := by
    have zero : row A.regular i R.H = 0 :=
      (Exceptional.contracted (σ := μ) ⟨i, hi⟩).zero rep
    have h : row A.regular i D = 0 := by
      rcases cover i hi with h | h
      · exact he i h
      rw [h] at ha
      exact ha
    simp [V, h, zero]
  have test (U) := numericalZero q cart rho hz hv U
  have eq := test R.F
  simp only [V, map_sub, map_smul, smul_eq_mul, hf, mul_zero, zero_sub, neg_eq_zero] at eq
  have hc := (mul_eq_zero.mp eq).resolve_right g.horizontal.ne'
  have h := test W
  simp only [V, hc, zero_smul, sub_zero, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left g.big.ne'

include q cart rho g cover rep in
/-- The intersection matrix with vertical exceptional primes has full column rank. -/
theorem transformsLe : t.transforms.length ≤ E.card := by
  classical
  let T := t.transforms.toFinset
  have mem (i : T) : i.val ∈ t.transforms := List.mem_toFinset.mp i.property
  let sumD : (T → ℤ) →ₗ[ℤ] SchemeWeilDivisor A.X :=
    ∑ i : T, (LinearMap.proj i).smulRight i.val
  let test : (T → ℤ) →ₗ[ℤ] (E → ℤ) :=
    LinearMap.pi fun i ↦ (row A.regular i.val).comp sumD
  have inj : Function.Injective test := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have eval (W) : A.regular.pairing W (sumD x) =
        ∑ i : T, x i * A.regular.pairing W i.val := by
      simp [sumD, LinearMap.sum_apply, map_sum]
    have base (U) : A.regular.pairing (t.total U) (sumD x) = 0 := by
      rw [eval]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [pairing_comm, t.vertical U _ (mem i), mul_zero]
    have zero := detects q cart rho g cover rep (g.sectionPull.symm ▸ base S)
      (g.fibrePull.symm ▸ base P) (fun i hi ↦ congrFun hx ⟨i, hi⟩)
    funext i
    have z := zero i.val
    rw [eval, Finset.sum_eq_single i, t.squares _ (mem i)] at z
    · simpa using z
    · intro j _ ne
      rw [t.disjoint _ (mem i) _ (mem j) (fun h ↦ ne (Subtype.ext h.symm)), mul_zero]
    · simp
  have le := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Module.finrank_pi, Fintype.card_coe, T, List.toFinset_card_of_nodup t.distinct]
    using le

/-- The vertical part of the exceptional locus of the resolution. -/
def verticalPrimes (μ : A.X ⟶ Z) [IsModification μ] (R : RuledModel A.regular) :
    Finset (CodimensionOnePoint A.X) := by
  classical
  exact (finite_exceptional A.regular μ).toFinset.filter
    fun i ↦ IsClosed {R.ruling.g (i : A.X)}

omit [AlgebraicGeometry.IsIntegral Z] [IsNormalScheme Z] [AlgebraicGeometry.IsNoetherian Z] in
theorem mem_verticalPrimes (i : CodimensionOnePoint A.X) :
    i ∈ verticalPrimes μ R ↔ IsClosed {μ (i : A.X)} ∧ IsClosed {R.ruling.g (i : A.X)} := by
  classical
  simp [verticalPrimes]

variable [IsAlgClosed k] (span : SectionFibreSpan B S P)
  (sectionOnly : ∀ i : CodimensionOnePoint A.X, IsClosed {μ (i : A.X)} →
    ¬ IsClosed {R.ruling.g (i : A.X)} → R.A = Finsupp.single i 1)

include q cart rho g rep span sectionOnly

/-- The number of vertical exceptional primes equals the number of point blowups. -/
theorem rankEquality : (verticalPrimes μ R).card = t.transforms.length := by
  apply le_antisymm
  · apply exceptionalCountLe g span
    · intro i hi
      exact (Exceptional.contracted (σ := μ) ⟨i, ((mem_verticalPrimes i).mp hi).1⟩).zero rep
    · exact fun i hi ↦ ((mem_verticalPrimes i).mp hi).2
  · apply transformsLe q cart rho g _ rep
    intro i hi
    by_cases cl : IsClosed {R.ruling.g (i : A.X)}
    · exact .inl ((mem_verticalPrimes i).mpr ⟨hi, cl⟩)
    · exact .inr (sectionOnly i hi cl)

variable (minimal : A.NoExceptionalFirstKind μ)
include minimal

theorem contractedOfPicard : ContractedComponents t R :=
  contractedOfRank g span (fun i hi ↦ ((mem_verticalPrimes i).mp hi).2)
    (rankEquality q cart rho g rep span sectionOnly) q cart minimal
    (fun i hi ↦ ((mem_verticalPrimes i).mp hi).1) rep

/-- Proposition 7.5 with the rank count derived from numerical rank one after pullback. -/
theorem excludedOfPicard (rank : R.RankOne) (cases : Alternatives R.data) {n : ℕ}
    (lattice : (assembled g (localFibres g span
      (contractedOfPicard q cart rho g rep span sectionOnly minimal))).Lattice n)
    (double : (assembled g (localFibres g span
      (contractedOfPicard q cart rho g rep span sectionOnly minimal))).CoverGeometry) : False :=
  excludedOfSpan g span (contractedOfPicard q cart rho g rep span sectionOnly minimal)
    rank cases lattice double

end Surfaces.Geonormal.PointSequence
