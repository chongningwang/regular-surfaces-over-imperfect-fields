/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Affine.GeometricStalks

/-! # Odd Cartier multiples on a geometric normalization -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Surfaces.Red.Frobenius

namespace Surfaces.Red.Kummer

universe u

open TauCeti.AlgebraicGeometry.Scheme IsLocalRing
open TauCeti.AlgebraicGeometry.SchemeWeilDivisor

variable {A B : Type u} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra.HasGoingDown A B]

theorem OddPowers.localEquation
    (h : OddPowers (algebraMap A B)) (Q : Ideal B) [Q.IsPrime] (height : Q.height = 1)
    (t : B) (ht : t ∈ Q) (ht0 : t ≠ 0) :
    ∃ p : ℕ, Odd p ∧ ∃ b u : B, t ^ p = b * u ∧ u ∉ Q ∧
      ∀ R : Ideal B, R.IsPrime → (b ∈ R ↔ Q ≤ R) := by
  have := h.integral
  have hP : (Q.under A).height = 1 :=
    (Q.height_eq_height_under_of_isIntegral_of_hasGoingDown (R := A)).symm.trans height
  obtain ⟨a, ha, prime⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot
    (inferInstance : (Q.under A).IsPrime) ((Q.under A).ne_bot_of_height_eq_one hP)
  have span := (Q.under A).eq_span_singleton_of_height_eq_one hP ha prime
  obtain ⟨p, odd, x, hx⟩ := h t
  have hp := odd.pos
  have hx0 : x ≠ 0 := fun e ↦ pow_ne_zero p ht0 (hx.symm.trans (by rw [e, map_zero]))
  obtain ⟨c, eq, nd⟩ := (prime.finiteMultiplicity_iff_ne_zero.mpr hx0).exists_eq_pow_mul_and_not_dvd
  have out : algebraMap A B c ∉ Q := by
    change c ∉ Q.under A
    rw [span, Ideal.mem_span_singleton]
    exact nd
  rw [eq, map_mul, map_pow] at hx
  refine ⟨p, odd, _, _, hx.symm, out, fun R hR ↦ ⟨fun hb z hz ↦ ?_, fun le ↦ le ?_⟩⟩
  · obtain ⟨m, hm, y, hy⟩ := h z
    have mem : y ∈ Q.under A := by
      change algebraMap A B y ∈ Q
      rw [hy]
      exact Ideal.pow_mem_of_mem Q hz m hm.pos
    rw [span, Ideal.mem_span_singleton] at mem
    apply hR.mem_of_pow_mem m
    rw [← hy]
    exact R.mem_of_dvd (map_dvd (algebraMap A B) mem) (hR.mem_of_pow_mem _ hb)
  · exact (Ideal.IsPrime.mem_or_mem (inferInstance : Q.IsPrime)
      (hx.symm ▸ Ideal.pow_mem_of_mem Q ht p hp)).resolve_right out

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]

private theorem odd_orders {x : X} (t : CodimensionOnePoint X) (sp : (t : X) ⤳ x)
    {A : Type u} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    (f : A →+* X.presheaf.stalk x) (inj : Function.Injective f)
    (height : OddPowers f) :
    ∃ p : ℕ, Odd p ∧ ∃ g : Additive X.functionFieldˣ, ∀ y : CodimensionOnePoint X, (y : X) ⤳ x →
      SchemeWeilDivisor.orderAt y g = (Finsupp.single t (p : ℤ)) y := by
  let B := X.presheaf.stalk x
  let Q := (maximalIdeal (X.presheaf.stalk (t : X))).comap (X.presheaf.stalkSpecializes sp).hom
  let j := algebraMap B X.functionField
  let _ := f.toAlgebra
  have h : OddPowers (algebraMap A B) := height
  have := h.integral
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  obtain ⟨b, hb, one⟩ := uniformizer sp
  have mem : b ∈ Q := by
    by_contra out
    have zero := (ord_algebraMap_stalk_eq_zero_iff t.property sp hb).mpr out
    exact one_ne_zero (one.symm.trans zero)
  obtain ⟨p, odd, c, d, eq, hd, supp⟩ := h.localEquation Q (height_of_specializes sp) b mem hb
  have ne := (mul_ne_zero_iff.mp (show c * d ≠ 0 by rw [← eq]; exact pow_ne_zero _ hb))
  have jc : j c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B _)).mpr ne.1
  have jd : j d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B _)).mpr ne.2
  refine ⟨p, odd, Additive.ofMul (Units.mk0 _ jc), fun y hy ↦ ?_⟩
  rw [SchemeWeilDivisor.orderAt_apply]
  change X.ord (j c) (y : X) = _
  by_cases e : y = t
  · subst y
    have zd := (ord_algebraMap_stalk_eq_zero_iff t.property sp ne.2).mpr hd
    have val := congrArg (fun z ↦ X.ord (j z) (t : X)) eq
    change X.ord (j (b ^ p)) (t : X) = X.ord (j (c * d)) (t : X) at val
    rw [map_pow, X.ord_pow, map_mul, X.ord_mul jc jd, one, zd, mul_one, add_zero] at val
    rw [Finsupp.single_eq_same, val]
  · rw [Finsupp.single_eq_of_ne e]
    apply (ord_algebraMap_stalk_eq_zero_iff y.property hy ne.1).mpr
    intro mem'
    have le := (supp _ (Ideal.comap_isPrime _ _) |>.mp mem')
    exact e (CodimensionOnePoint.eq_of_specializes
      (specializes_of_comap_stalkSpecializes_maximalIdeal_le sp hy le)).symm

omit [IsNormalScheme X] in
private theorem spread (D : SchemeWeilDivisor X)
    (x : X) (g : Additive X.functionFieldˣ)
    (hg : ∀ y : CodimensionOnePoint X, (y : X) ⤳ x → orderAt y g = D y) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y : CodimensionOnePoint X, (y : X) ∈ U → D y = orderAt y g := by
  let bad := {y : CodimensionOnePoint X | orderAt y g ≠ D y}
  have finite : bad.Finite := by
    refine ((finite_support_orderAt g).union D.support.finite_toSet).subset ?_
    intro y hy
    by_cases zero : orderAt y g = 0
    · exact Or.inr (Finsupp.mem_support_iff.mpr fun e ↦ hy (zero.trans e.symm))
    exact Or.inl zero
  let Z := ⋃ y ∈ bad, closure {(y : X)}
  have closed : IsClosed Z := Set.Finite.isClosed_biUnion finite fun _ _ ↦ isClosed_closure
  refine ⟨⟨Zᶜ, closed.isOpen_compl⟩, ?_, fun y hy ↦ ?_⟩
  · intro hx
    obtain ⟨y, hb, mem⟩ := Set.mem_iUnion₂.mp hx
    exact hb (hg y (specializes_iff_mem_closure.mpr mem))
  · by_contra hn
    exact hy (Set.mem_iUnion₂.mpr ⟨y, Ne.symm hn, subset_closure rfl⟩)

omit [IsNormalScheme X] in
/-- Each point needs only a single odd exponent. Compactness gives one exponent
for the whole divisor by multiplying those for a finite subcover. -/
private theorem common_multiple (D : SchemeWeilDivisor X)
    (germs : ∀ x : X, ∃ n : ℕ, Odd n ∧ ∃ g : Additive X.functionFieldˣ,
      ∀ y : CodimensionOnePoint X, (y : X) ⤳ x → orderAt y g = (n • D) y) :
    ∃ n : ℕ, Odd n ∧ IsLocallyPrincipal (n • D) := by
  choose n hn g hg using germs
  choose U hx hu using fun x ↦ spread (n x • D) x (g x) (hg x)
  obtain ⟨s, cover⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set X))
    (fun x ↦ (U x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨∏ x ∈ s, n x, Finset.prod_induction n Odd (fun _ _ ↦ Odd.mul) odd_one
    (fun x _ ↦ hn x), isLocallyPrincipal_iff.mpr ?_⟩
  intro x
  obtain ⟨z, hz, mem⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ x))
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem n hz
  refine ⟨U z, mem, d • g z, fun y hy ↦ ?_⟩
  rw [hd, mul_comm, mul_smul, map_nsmul, ← hu z y hy]
  rfl

variable {Z : Scheme.{u}} [IsIntegral Z]
  [∀ z : Z, UniqueFactorizationMonoid (Z.presheaf.stalk z)]

/-- If odd powers descend to factorial stalks, every Weil divisor has odd Cartier index. -/
theorem odd_cartier_of_stalks (q : X ⟶ Z) [IsDominant q]
    (powers : ∀ x, OddPowers (q.stalkMap x).hom) (D : SchemeWeilDivisor X) :
    ∃ n : ℕ, Odd n ∧ ∃ E : Scheme.CartierDivisor X, E.toWeilDivisor = n • D := by
  suffices h : ∃ n : ℕ, Odd n ∧ n • D ∈ locallyPrincipalSubgroup X by
    obtain ⟨n, hn, mem⟩ := h
    exact ⟨n, hn, (glue (mem_locallyPrincipalSubgroup.mp mem)).exists⟩
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, odd_one, by simp⟩
  | add D E ih jh =>
    obtain ⟨n, hn, a⟩ := ih
    obtain ⟨m, hm, b⟩ := jh
    refine ⟨n * m, hn.mul hm, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm n m D]
    exact add_mem ((locallyPrincipalSubgroup X).nsmul_mem a m)
      ((locallyPrincipalSubgroup X).nsmul_mem b n)
  | single t a =>
    have prime : ∃ n : ℕ, Odd n ∧
        IsLocallyPrincipal (n • (Finsupp.single t 1 : SchemeWeilDivisor X)) := by
      apply common_multiple
      intro x
      by_cases sp : (t : X) ⤳ x
      · obtain ⟨n, hn, g, hg⟩ := odd_orders t sp (q.stalkMap x).hom
          (q.stalkMap_injective_of_isDominant x) (powers x)
        exact ⟨n, hn, g, by simpa only [Finsupp.smul_single, nsmul_eq_mul, mul_one] using hg⟩
      refine ⟨1, odd_one, 0, fun y hy ↦ ?_⟩
      have ne : y ≠ t := by rintro rfl; exact sp hy
      rw [map_zero, one_smul, Finsupp.single_eq_of_ne ne]
    obtain ⟨n, hn, h⟩ := prime
    refine ⟨n, hn, ?_⟩
    have eq : n • (Finsupp.single t a : SchemeWeilDivisor X) =
        a • (n • (Finsupp.single t 1 : SchemeWeilDivisor X)) := by
      rw [smul_comm, Finsupp.smul_single a, smul_eq_mul, mul_one]
    rw [eq]
    exact (locallyPrincipalSubgroup X).zsmul_mem (mem_locallyPrincipalSubgroup.mpr h) a

end Surfaces.Red.Kummer
