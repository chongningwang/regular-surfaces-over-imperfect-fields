/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootAlgebra
public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot

/-! # Finite duality on a binomial fiber under a change of generator -/

@[expose] public noncomputable section

namespace Surfaces.Eff.RootAlgebra

universe u
open Polynomial

variable {R : Type u} [CommRing R] {n : ℕ} (h : R) (hn : 0 < n)

/-- The coefficient of the highest basis monomial. -/
def residue : RootAlgebra n h →ₗ[R] R :=
  AdjoinRoot.lastCoeff (monic_X_pow_sub_C h hn.ne')

theorem residue_frobenius : (residue h hn).IsFrobeniusFunctional :=
  (AdjoinRoot.isSymmetricFrobeniusFunctional_lastCoeff
    (monic_X_pow_sub_C h hn.ne')).isFrobeniusFunctional

theorem residue_pow [Nontrivial R] (i : Fin n) :
    residue h hn (gen n h ^ i.val) = if i.val + 1 = n then 1 else 0 := by
  rw [residue, gen, AdjoinRoot.lastCoeff_root_pow _ (by
    rw [natDegree_X_pow_sub_C]
    exact i.isLt), natDegree_X_pow_sub_C]

variable {b : Rˣ} (hb : b ^ n = 1)

/-- Pullback along y ↦ b y, with the base fixed. -/
def dilate (hb : b ^ n = 1) : RootAlgebra n h →ₐ[R] RootAlgebra n h :=
  lift (Algebra.ofId R _) (algebraMap R _ b.val * gen n h) (by
    rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hb, Units.val_one, map_one,
      one_mul, gen_pow]
    rfl)

@[simp] theorem dilate_gen :
    dilate h hb (gen n h) = algebraMap R _ b.val * gen n h := lift_gen _ _ _

/-- The dual action is contragredient. The functional itself acquires b⁻¹
under precomposition with the coordinate pullback. -/
theorem residue_dilate (z : RootAlgebra n h) :
    b.val * residue h hn (dilate h hb z) = residue h hn z := by
  nontriviality R
  have basis_case (i : Fin n) :
      b.val * residue h hn (dilate h hb (gen n h ^ i.val)) =
        residue h hn (gen n h ^ i.val) := by
    rw [map_pow, dilate_gen, mul_pow, ← map_pow, ← Algebra.smul_def, map_smul,
      smul_eq_mul, residue_pow]
    split
    · rename_i hi
      rw [mul_one, ← pow_succ', hi, ← Units.val_pow_eq_pow_val, hb, Units.val_one]
    · simp
  rw [← expand n h hn z, map_sum, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, AlgHom.commutes, ← Algebra.smul_def, ← Algebra.smul_def,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm, basis_case]

/-- Multiplication by a unit preserves nondegeneracy over any test ring. -/
theorem residue_unit (u : Rˣ) :
    (u.val • residue h hn).IsFrobeniusFunctional := by
  have hf := residue_frobenius h hn
  rw [LinearMap.isFrobeniusFunctional_iff]
  constructor
  · intro z hz
    exact hf.eq_zero_of_forall_left fun w ↦ u.isUnit.mul_right_eq_zero.mp (hz w)
  · intro z hz
    exact hf.eq_zero_of_forall_right fun w ↦ u.isUnit.mul_right_eq_zero.mp (hz w)

/-- The pairing is perfect even over rings with zero divisors. The complementary
powers of y give the basis dual to the power basis. -/
theorem residue_perfect :
    Function.Bijective ((LinearMap.mul R (RootAlgebra n h)).compr₂ (residue h hn)) := by
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    apply (residue_frobenius h hn).eq_zero_of_forall_left
    intro z
    rw [sub_mul, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hab z
  · intro f
    nontriviality R
    have pair (i j : Fin n) :
        residue h hn (gen n h ^ (n - 1 - i.val) * gen n h ^ j.val) =
          if i = j then 1 else 0 := by
      rw [← pow_add]
      by_cases e : n - 1 - i.val + j.val < n
      · rw [residue_pow h hn ⟨_, e⟩]
        dsimp only
        split_ifs <;> first | rfl | omega
      · let l := n - 1 - i.val + j.val - n
        have hl : l + 1 < n := by unfold l; omega
        rw [show n - 1 - i.val + j.val = n + l by unfold l; omega, pow_add, gen_pow,
          ← Algebra.smul_def, map_smul, residue_pow h hn ⟨l, by omega⟩]
        simp [hl.ne, show i ≠ j by omega]
    refine ⟨∑ i : Fin n, f (gen n h ^ i.val) • gen n h ^ (n - 1 - i.val), ?_⟩
    apply (basis n h hn).ext
    intro j
    rw [basis_apply]
    change residue h hn ((_ : RootAlgebra n h) * gen n h ^ j.val) = _
    simp [Finset.sum_mul, pair]

/-- Preservation of this form would exclude every nontrivial dilation. -/
theorem residue_preserved_iff :
    (∀ z, residue h hn (dilate h hb z) = residue h hn z) ↔ b = 1 := by
  constructor
  · intro H
    nontriviality R
    let i : Fin n := ⟨n - 1, by omega⟩
    have e := residue_dilate h hn hb (gen n h ^ i.val)
    rw [H, residue_pow, ite_eq_left (show i.val + 1 = n by simp [i, Nat.sub_add_cancel hn]),
      mul_one] at e
    exact Units.ext e
  · intro e z
    simpa [e] using residue_dilate h hn hb z

/-- Transport of the linear functional with a simultaneous change of base differential. -/
theorem residue_transport (a : Rˣ) (z : RootAlgebra n h) :
    ((a * b).val • residue h hn) (dilate h hb z) = a.val * residue h hn z := by
  rw [LinearMap.smul_apply, smul_eq_mul, Units.val_mul, mul_assoc, residue_dilate]

end Surfaces.Eff.RootAlgebra
