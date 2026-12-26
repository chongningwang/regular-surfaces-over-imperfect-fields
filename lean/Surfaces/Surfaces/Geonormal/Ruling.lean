/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Numerical exclusion of a ruling (Geonormal, Proposition 7.5)

The geometric inputs are separated into fibre conditions, intersection and lattice
identities, the alternatives of Lemma 7.4 and the final double-cover calculation.
All equalities of intersection numbers are written with nonnegative terms on each side.
-/

public section

namespace Surfaces.Geonormal

/-- Multiplicity of the surviving component and blowup coefficients in chronological order. -/
structure Fibre where
  m : ℕ
  coeffs : List ℕ

/-- Local geometric inputs. The first three blowups create multiplicities at most 1, 2, 3. -/
structure Fibre.Valid (a : ℕ) (f : Fibre) : Prop where
  mult : 2 ≤ f.m
  divides : f.m ∣ a
  centres : min f.m 4 ≤ f.coeffs.length
  bounds : ∀ c ∈ f.coeffs, 0 < c ∧ c < a ∧ a / f.m ∣ c
  decreasing : f.coeffs.Pairwise (· ≥ ·)
  firstTwo : ∀ x y xs, f.coeffs = x :: y :: xs → x + y ≤ a

/-- Here a = H·F, b = -A², h = H², M = -K·H and the lattice determinant is 2p^e. -/
structure RulingData where
  p : ℕ
  a : ℕ
  b : ℕ
  h : ℕ
  M : ℕ
  e : ℕ
  fibres : List Fibre

@[expose] def RulingData.coeffs (D : RulingData) := D.fibres.flatMap Fibre.coeffs

@[expose] def squares (xs : List ℕ) := (xs.map fun x => x ^ 2).sum

/-- The numerical conclusion of Lemma 7.4. Its geometric derivation requires p ≥ 13. -/
@[expose] def Alternatives (D : RulingData) : Prop :=
  D.a ≤ 2 ∨ (D.a = 3 ∧ (D.p = 13 ∨ D.p = 17) ∧ D.h = 2 * D.p) ∨
    (D.a = 4 ∧ D.p = 13 ∧ D.h = 26 ∧ D.b = 2)

/-- Inputs common to the branches. The slope bound is M a ≤ 2 H² from λ a ≤ 2. -/
structure RulingConstraints (D : RulingData) : Prop where
  prime : D.p.Prime
  large : 7 ≤ D.p
  positive : 0 < D.a
  valid : ∀ f ∈ D.fibres, f.Valid D.a
  hPos : 0 < D.h
  hDvd : 2 * D.p ∣ D.h
  mPos : 0 < D.M
  mDvd : D.p - 1 ∣ D.M
  slope : D.M * D.a ≤ 2 * D.h
  selfInt : D.h + squares D.coeffs = D.a ^ 2 * D.b
  canonical : D.M + D.coeffs.sum = D.a * (D.b + 2)
  determinant : 2 * D.p ^ D.e * D.a ^ 2 = D.h * (D.fibres.map fun f => f.m ^ 2).prod

variable {D : RulingData}

private theorem coeffBounds (C : RulingConstraints D) :
    ∀ x ∈ D.coeffs, 0 < x ∧ x < D.a := by
  intro x hx
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp hx
  obtain ⟨lo, hi, _⟩ := (C.valid f hf).bounds x h
  exact ⟨lo, hi⟩

private theorem largeM (C : RulingConstraints D) (ha : 3 ≤ D.a) (hh : D.h = 2 * D.p) :
    D.M = D.p - 1 := by
  have hs := (Nat.mul_le_mul_left D.M ha).trans C.slope
  have hp := C.large
  have hm := C.mPos
  obtain ⟨k, hk⟩ := C.mDvd
  by_cases h : 2 ≤ k
  · have := Nat.mul_le_mul_left (D.p - 1) h
    omega
  rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> simp at hk <;> omega

private theorem smallSquares (xs : List ℕ) (hb : ∀ x ∈ xs, 0 < x ∧ x < 4)
    (h : squares xs ≤ xs.sum + 2) :
    (squares xs = xs.sum ∧ xs = List.replicate xs.length 1) ∨
    (squares xs = xs.sum + 2 ∧ xs.sum = xs.length + 1 ∧
      xs.Perm (2 :: List.replicate (xs.length - 1) 1)) := by
  induction xs with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp hb
    change x ^ 2 + squares xs ≤ x + xs.sum + 2 at h
    have hsq : x ^ 2 = x ∨ (x = 2 ∧ x ^ 2 = 4) ∨ (x = 3 ∧ x ^ 2 = 9) := by
      rcases show x = 1 ∨ x = 2 ∨ x = 3 by omega with rfl | rfl | rfl <;> decide
    have hx1 : x ^ 2 = x → x = 1 := by
      rcases show x = 1 ∨ x = 2 ∨ x = 3 by omega with rfl | rfl | rfl <;> decide
    simp only [List.sum_cons, List.length_cons, Nat.add_sub_cancel]
    change (x ^ 2 + squares xs = _ ∧ _) ∨ (x ^ 2 + squares xs = _ ∧ _)
    rcases ih ht (by omega) with ⟨he, hr⟩ | ⟨he, hs, hr⟩
    · rcases show x = 1 ∨ x = 2 by omega with rfl | rfl
      · exact .inl ⟨by omega, by rw [List.replicate_succ, ← hr]⟩
      · have hl : xs.sum = xs.length := by
          conv => lhs; rw [hr]
          simp
        exact .inr ⟨by omega, by omega, List.Perm.cons 2 (List.Perm.of_eq hr)⟩
    · have hlen := hr.length_eq
      simp only [List.length_cons, List.length_replicate] at hlen
      have hx' : x = 1 := by omega
      subst x
      refine .inr ⟨by omega, by omega, ?_⟩
      apply (hr.cons 1).trans
      apply (List.Perm.swap 2 1 _).trans
      rw [← List.replicate_succ, show xs.length - 1 + 1 = xs.length by omega]

/-- The two moments force precisely the three coefficients 2, 1, 1. -/
theorem fourCoefficients {xs : List ℕ} (hb : ∀ x ∈ xs, 0 < x ∧ x < 4)
    (hs : xs.sum = 4) (hq : squares xs = 6) : xs.Perm [2, 1, 1] := by
  rcases smallSquares xs hb (by omega) with ⟨he, _⟩ | ⟨_, hl, hp⟩
  · omega
  rw [show xs.length = 3 by omega] at hp
  exact hp

private theorem fibreLength {f : Fibre} (hf : f ∈ D.fibres) :
    f.coeffs.length ≤ D.coeffs.length := by
  unfold RulingData.coeffs
  revert hf
  induction D.fibres with
  | nil => simp
  | cons g gs ih =>
    intro hf
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hf with rfl | h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

/-- A coefficient 1 forces multiplicity four, which requires at least four centres. -/
theorem noRuling_four (C : RulingConstraints D) (ha : D.a = 4) (hp : D.p = 13)
    (hh : D.h = 26) (hb : D.b = 2) : False := by
  have hm := largeM C (by omega) (by omega)
  have hs := C.canonical
  have hq := C.selfInt
  have bounds := coeffBounds C
  rw [ha] at bounds
  rw [ha, hb] at hs hq
  have perm := fourCoefficients bounds (by omega) (by omega)
  have h1 : 1 ∈ D.coeffs := perm.mem_iff.mpr (by simp)
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h1
  have v := C.valid f hf
  have lo := v.mult
  have hi := v.centres
  have n := fibreLength (D := D) hf
  have l : D.coeffs.length = 3 := perm.length_eq
  have hd := v.divides
  have hc := (v.bounds 1 h).2.2
  rw [ha] at hd hc
  rcases show f.m = 2 ∨ f.m = 3 by omega with h2 | h3
  · rw [h2] at hc
    exact absurd hc (by decide)
  · rw [h3] at hd
    exact absurd hd (by decide)

private theorem threeMoments (xs : List ℕ) (hb : ∀ x ∈ xs, 0 < x ∧ x < 3) :
    squares xs + 2 * xs.length = 3 * xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp hb
    have := ih ht
    change x ^ 2 + squares xs + 2 * (xs.length + 1) = 3 * (x + xs.sum)
    rcases show x = 1 ∨ x = 2 by omega with rfl | rfl <;> omega

private theorem threeLength {f : Fibre} (v : f.Valid 3) : 3 ≤ f.coeffs.length := by
  have hm := (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _ v.divides
  have := v.mult
  have := v.centres
  omega

private theorem threeSum {f : Fibre} (v : f.Valid 3) :
    f.coeffs.sum ≤ f.coeffs.length + 1 := by
  have len := threeLength v
  match h : f.coeffs with
  | [] | [_] => simp [h] at len
  | x :: y :: xs =>
    have hx := v.firstTwo x y xs h
    have dec := v.decreasing
    rw [h, List.pairwise_cons, List.pairwise_cons] at dec
    have hy := dec.1 y (by simp)
    have hsum : xs.sum ≤ xs.length := by
      have bound : ∀ z ∈ xs, z ≤ 1 := fun z hz => by
        have := dec.2.1 z hz
        omega
      clear dec h len
      induction xs with
      | nil => exact le_rfl
      | cons z zs ih =>
        obtain ⟨hz, ht⟩ := List.forall_mem_cons.mp bound
        have := ih ht
        simp only [List.sum_cons, List.length_cons]
        omega
    simp only [List.sum_cons, List.length_cons]
    omega

/-- The moments force two or four centres. In the latter case only one fibre fits. -/
theorem noRuling_three (C : RulingConstraints D) (ha : D.a = 3)
    (hp : D.p = 13 ∨ D.p = 17) (hh : D.h = 2 * D.p) : False := by
  have hm := largeM C (by omega) hh
  have hs := C.canonical
  have hq := C.selfInt
  have bounds := coeffBounds C
  have v := C.valid
  rw [ha] at hs hq bounds v
  have mom := threeMoments _ bounds
  have count : D.p + 2 * D.coeffs.length = 21 := by omega
  have lower : D.coeffs.length ≤ D.coeffs.sum := by
    clear mom
    revert bounds
    generalize D.coeffs = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro h
      obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
      have := ih ht
      simp only [List.sum_cons, List.length_cons]
      omega
  cases hf : D.fibres with
  | nil => simp [RulingData.coeffs, hf] at count; omega
  | cons f fs =>
    rw [hf] at v
    obtain ⟨vf, vs⟩ := List.forall_mem_cons.mp v
    have lf := threeLength vf
    simp only [RulingData.coeffs, hf, List.flatMap_cons, List.length_append] at count
    cases fs with
    | nil =>
      have sf := threeSum vf
      simp [RulingData.coeffs, hf] at hs lower
      simp at count
      omega
    | cons g gs =>
      have lg := threeLength (vs g (by simp))
      rw [List.flatMap_cons, List.length_append] at count
      omega

private theorem powMod {p : ℕ} (hp : 7 ≤ p) (e : ℕ) : p ^ e ≡ 1 [MOD p - 1] := by
  have hm : Nat.ModEq (p - 1) p 1 := by
    rw [Nat.ModEq, Nat.mod_eq_sub_mod (show p - 1 ≤ p by omega)]
    rw [show p - (p - 1) = 1 by omega]
  simpa using hm.pow e

/-- The bundle congruence, also used in the standalone blueprint. -/
theorem noBundle {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) (a e : ℕ) (ha : a = 1 ∨ a = 2)
    (hd : p - 1 ∣ a * (2 * p ^ e + 2)) : False := by
  have q := (((powMod h e).mul_left 2).add_right 2).mul_left a
  have dvd : p - 1 ∣ a * 4 := Nat.dvd_of_mod_eq_zero (q.symm.trans
    (Nat.modEq_zero_iff_dvd.mpr hd))
  have ub := Nat.le_of_dvd (by omega : 0 < a * 4) dvd
  have htest : ∀ n : Fin 10, 7 ≤ n.val → Nat.Prime n.val → n.val = 7 := by decide
  have h7 : p = 7 := htest ⟨p, by omega⟩ h hp
  subst p
  rcases ha with rfl | rfl <;> revert dvd <;> decide

/-- In a bundle the two formulas for h give b = 2p^e. -/
theorem noRuling_bundle (C : RulingConstraints D) (ha : D.a ≤ 2)
    (hf : D.fibres = []) : False := by
  have hq := C.selfInt
  have hs := C.canonical
  have hd := C.determinant
  simp only [RulingData.coeffs, hf, squares, List.flatMap_nil, List.map_nil, List.sum_nil,
    List.prod_nil, Nat.add_zero, Nat.mul_one] at hq hs hd
  have pos := C.positive
  have hb : D.b = 2 * D.p ^ D.e := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos pos (n := 2))
    rw [Nat.mul_comm D.b, ← hq, hd]
  apply noBundle C.prime C.large D.a D.e (by omega)
  rw [← hb, ← hs]
  exact C.mDvd

open Matrix

/-- Applying the adjugate and evaluating at the coordinate 1 proves divisibility
of the determinant itself, including all prime multiplicities. -/
theorem dvdDetOfMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (v w : ι → ℤ) (i : ι) (d : ℕ) (hi : v i = 1) (hv : A *ᵥ v = (d : ℤ) • w) :
    d ∣ A.det.natAbs := by
  have h := congrArg (fun x => A.adjugate *ᵥ x) hv
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul] at h
  have he := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul, hi, mul_one] at he
  rw [← Int.natAbs_natCast d, Int.natAbs_dvd_natAbs]
  exact ⟨_, he⟩

/-- Geometric output needed only for the long chain. A is the exceptional matrix
of the double cover, v represents A₊ - A₋ + b(u₊ - u₋), and i indexes A₊. -/
@[expose] def DoubleCoverInput (D : RulingData) : Prop :=
  D.a = 2 → ∀ f, D.fibres = [f] → f.m = 2 →
    (∀ c ∈ f.coeffs, c = 1) → 4 ≤ f.coeffs.length → Even f.coeffs.length →
    ∃ (n r : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) (i : Fin n),
      A.det.natAbs = D.p ^ r ∧ v i = 1 ∧ A *ᵥ v = ((2 * D.b - 1 : ℕ) : ℤ) • w

private theorem singleFibre (C : RulingConstraints D) (ha : D.a = 2)
    {f : Fibre} {fs : List Fibre} (hf : D.fibres = f :: fs) :
    fs = [] ∧ D.h = 2 * D.p ^ D.e := by
  have hd := C.determinant
  have v := C.valid
  rw [ha, hf] at hd v
  have mult : ∀ g ∈ f :: fs, g.m = 2 := by
    intro g hg
    have vg := v g hg
    have := Nat.le_of_dvd (by decide : 0 < 2) vg.divides
    have := vg.mult
    omega
  rw [List.map_cons, List.prod_cons, mult f (by simp)] at hd
  cases fs with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Nat.mul_one] at hd
    exact ⟨rfl, by omega⟩
  | cons g gs =>
    rw [List.map_cons, List.prod_cons, mult g (by simp), ← Nat.mul_assoc,
      ← Nat.mul_assoc] at hd
    have even : Even (D.p ^ D.e) := by
      let z := (gs.map fun i => i.m ^ 2).prod
      have eq : 2 * D.p ^ D.e * 4 = 16 * (D.h * z) := by
        rw [show (2 : ℕ) ^ 2 = 4 by decide] at hd
        rw [hd, Nat.mul_assoc D.h 4 4, Nat.mul_comm D.h (4 * 4), Nat.mul_assoc]
      exact ⟨D.h * z, by omega⟩
    have hp := C.large
    exact False.elim (Nat.not_even_iff_odd.mpr ((C.prime.odd_of_ne_two (by omega)).pow) even)

private theorem twoCongruence (C : RulingConstraints D) (r : ℕ)
    (eq : D.M + D.p ^ r = 2 * D.p ^ D.e + 3) : False := by
  have h := (Nat.modEq_zero_iff_dvd.mpr C.mDvd).add (powMod C.large r)
  rw [eq] at h
  have q := ((powMod C.large D.e).mul_left 2).add_right 3
  have h51 : 5 ≡ 1 [MOD D.p - 1] := q.symm.trans h
  have hp := C.large
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 5 < D.p - 1),
    Nat.mod_eq_of_lt (by omega : 1 < D.p - 1)] at h51
  omega

/-- With reducible fibres, the determinant forces a single fibre. The short chain
gives the required power directly and only the long chain invokes the cover. -/
theorem noRuling_two (C : RulingConstraints D) (ha : D.a ≤ 2)
    (hne : D.fibres ≠ []) (cover : DoubleCoverInput D) : False := by
  obtain ⟨f, fs, hf⟩ := List.exists_cons_of_ne_nil hne
  have v := C.valid f (by simp [hf])
  have mlo := v.mult
  have mhi := Nat.le_of_dvd C.positive v.divides
  have a : D.a = 2 := by omega
  have m : f.m = 2 := by omega
  obtain ⟨rfl, hh⟩ := singleFibre C a hf
  have ones : ∀ c ∈ f.coeffs, c = 1 := fun c hc => by
    have := v.bounds c hc
    omega
  have sums : squares f.coeffs = f.coeffs.length ∧ f.coeffs.sum = f.coeffs.length := by
    revert ones
    generalize f.coeffs = xs
    induction xs with
    | nil => simp [squares]
    | cons x xs ih =>
      intro h
      obtain ⟨rfl, ht⟩ := List.forall_mem_cons.mp h
      obtain ⟨hq, hs⟩ := ih ht
      change 1 ^ 2 + squares xs = xs.length + 1 ∧ 1 + xs.sum = xs.length + 1
      omega
  have hq := C.selfInt
  have hs := C.canonical
  simp only [RulingData.coeffs, hf, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    sums.1, sums.2, a] at hq hs
  have len := v.centres
  have power : ∃ r : ℕ, 2 * D.b - 1 = D.p ^ r := by
    by_cases short : f.coeffs.length = 2
    · exact ⟨D.e, by omega⟩
    have even : Even f.coeffs.length := ⟨2 * D.b - D.p ^ D.e, by omega⟩
    obtain ⟨n, r, A, u, w, i, det, hi, hu⟩ := cover a f hf m ones (by omega) even
    have hd := dvdDetOfMulVec A u w i _ hi hu
    rw [det] at hd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow C.prime).mp hd
    exact ⟨k, hk⟩
  obtain ⟨r, hr⟩ := power
  exact twoCongruence C r (by omega)

/-- Numerical exclusion in Proposition 7.5, conditional on the geometric inputs. -/
theorem noRuling (C : RulingConstraints D) (cases : Alternatives D)
    (cover : DoubleCoverInput D) : False := by
  rcases cases with ha | ⟨ha, hp, hh⟩ | ⟨ha, hp, hh, hb⟩
  · by_cases hf : D.fibres = []
    · exact noRuling_bundle C ha hf
    · exact noRuling_two C ha hf cover
  · exact noRuling_three C ha hp hh
  · exact noRuling_four C ha hp hh hb

end Surfaces.Geonormal
