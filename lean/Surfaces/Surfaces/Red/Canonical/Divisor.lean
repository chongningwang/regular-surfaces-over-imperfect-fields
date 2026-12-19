/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Socle
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
public import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Basic

/-! # Relative canonical divisors from finite duality in codimension one -/

public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open SchemeWeilDivisor WeilDivisor
open scoped TensorProduct

namespace Surfaces.Red.Canonical

universe u

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
  {E : Type*} [Field E] [Algebra E Y.functionField] {p : ℕ}
  {ι : Type*} [Fintype ι]

abbrev localRing (t : CodimensionOnePoint Y) :=
  (algebraMap (Y.presheaf.stalk (t : Y)) Y.functionField).range

theorem regular_order (t : CodimensionOnePoint Y) {a : Y.functionField}
    (ha : a ∈ localRing t) : 0 ≤ Y.ord a (t : Y) := by
  obtain ⟨b, rfl⟩ := ha
  exact Scheme.ord_algebraMap_stalk_nonneg t.property (specializes_refl _) b

/-- Codimension-one description of a relative canonical divisor D.
The diagonal annihilator is the inverse dualizing line. A primitive integral
generator at t is the chosen rational generator multiplied by a local equation of D. -/
@[expose] def Relative (E : Type*) [Field E] [Algebra E Y.functionField]
    (D : SchemeWeilDivisor Y) : Prop :=
  ∃ w : Y.functionField ⊗[E] Y.functionField, w ≠ 0 ∧ diagonal E w ∧
    ∀ t : CodimensionOnePoint Y, ∃ g : Y.functionField, g ≠ 0 ∧ Y.ord g (t : Y) = D t ∧
      ∀ a : Y.functionField, a • g • w ∈ lattice E (localRing t) ↔ a ∈ localRing t

/-- The same number of generators suffices at each prime and at the generic point. -/
@[expose] def LocalBases (E : Type*) [Field E] (Y : Scheme.{u}) [IsIntegral Y]
    [Algebra E Y.functionField] (ι : Type*) : Prop :=
  ∀ t : CodimensionOnePoint Y, ∃ b : ι → Y.functionField,
    Generates E (localRing t) b ∧ Algebra.adjoin E (Set.range b) = ⊤

theorem local_order [ExpChar Y.functionField p] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    {t : CodimensionOnePoint Y} {b : ι → Y.functionField} (gen : Generates E (localRing t) b)
    (nz : top E p b ≠ 0) {d : Y.functionField} (hd : d ≠ 0)
    (test : ∀ a : Y.functionField, a • d • top E p b ∈ lattice E (localRing t) ↔
      a ∈ localRing t) : Y.ord d (t : Y) = 0 := by
  have reg (a) : a * d ∈ localRing t ↔ a ∈ localRing t := by
    rw [← lattice_iff hp ht gen nz, mul_smul, test]
  have h := regular_order t ((reg 1).mpr (one_mem _))
  have k := regular_order t ((reg d⁻¹).mp (by rw [inv_mul_cancel₀ hd]; exact one_mem _))
  rw [one_mul] at h
  rw [Scheme.ord_inv] at k
  omega

abbrev orders (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y] := OrderSystem.ofScheme Y

/-- Compute the effective correction for a regular tuple with nonzero top product. -/
theorem correction [ExpChar Y.functionField p] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (bases : LocalBases E Y ι) {D : SchemeWeilDivisor Y} (rel : Relative E D)
    (x : ι → Y.functionField) (gen : Algebra.adjoin E (Set.range x) = ⊤)
    (reg : ∀ t, ∀ i, x i ∈ localRing (Y := Y) t) (nz : top E p x ≠ 0) :
    ∃ (C : SchemeWeilDivisor Y) (u : Additive Y.functionFieldˣ), 0 ≤ C ∧
      D + (p - 1) • C = (orders Y).principalDivisor u ∧
      ∀ t : CodimensionOnePoint Y, ∀ b : ι → Y.functionField,
        Generates E (localRing t) b → Algebra.adjoin E (Set.range b) = ⊤ →
        ∃ d ∈ localRing t, d ≠ 0 ∧ top E p x = (d ^ (p - 1)) • top E p b ∧
          C t = Y.ord d (t : Y) := by
  classical
  obtain ⟨w, hw, ann, test⟩ := rel
  obtain ⟨a, rfl⟩ := scalar hp ht gen nz ann
  have ha : a ≠ 0 := fun e ↦ hw (by rw [e, zero_smul])
  let u := -Additive.ofMul (Units.mk0 _ ha)
  let P := (orders Y).principalDivisor u
  have key (t : CodimensionOnePoint Y) (b : ι → Y.functionField)
      (loc : Generates E (localRing t) b) (rat : Algebra.adjoin E (Set.range b) = ⊤) :
      ∃ d ∈ localRing t, d ≠ 0 ∧ top E p x = (d ^ (p - 1)) • top E p b ∧
        D t + (↑(p - 1) : ℤ) * Y.ord d (t : Y) = P t := by
    obtain ⟨d, hd, e⟩ := comparison ht loc rat x (reg t)
    have nd : d ≠ 0 := fun h ↦ nz (by rw [e, h, zero_pow (by omega), zero_smul])
    have nb : top E p b ≠ 0 := fun h ↦ nz (by rw [e, h, smul_zero])
    obtain ⟨g, ng, val, eq⟩ := test t
    have z := local_order hp ht loc nb
      (mul_ne_zero (mul_ne_zero ng ha) (pow_ne_zero (p - 1) nd))
      (by intro r; rw [mul_smul, mul_smul, ← e]; exact eq r)
    rw [Scheme.ord_mul (mul_ne_zero ng ha) (pow_ne_zero _ nd), Scheme.ord_mul ng ha,
      Scheme.ord_pow, val] at z
    have pv : P t = -Y.ord a (t : Y) := by
      change coeff P t = _
      rw [show P = _ from rfl, OrderSystem.coeff_principalDivisor, OrderSystem.ofScheme_ord,
        show u = _ from rfl, map_neg, orderAt_apply]
      rfl
    exact ⟨d, hd, nd, e, by omega⟩
  let C := (P - D).mapRange (fun n ↦ n / (↑(p - 1) : ℤ)) (by simp)
  have c (t : CodimensionOnePoint Y) (v : ℤ)
      (h : D t + (↑(p - 1) : ℤ) * v = P t) : C t = v := by
    change (P t - D t) / (↑(p - 1) : ℤ) = v
    rw [← h, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by omega)]
  refine ⟨C, u, (WeilDivisor.nonneg_iff _).mpr ?_, ?_, ?_⟩
  · intro t
    obtain ⟨b, loc, rat⟩ := bases t
    obtain ⟨d, hd, _, _, e⟩ := key t b loc rat
    change 0 ≤ C t
    rw [c t _ e]
    exact regular_order t hd
  · ext t
    obtain ⟨b, loc, rat⟩ := bases t
    obtain ⟨d, _, _, _, e⟩ := key t b loc rat
    change D t + (↑(p - 1) : ℤ) * C t = P t
    rwa [c t _ e]
  · intro t b loc rat
    obtain ⟨d, hd, nd, eq, e⟩ := key t b loc rat
    exact ⟨d, hd, nd, eq, c t _ e⟩

end Surfaces.Red.Canonical
