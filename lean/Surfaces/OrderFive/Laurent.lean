/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import Red61.Surface.Quotient

/-! # A coefficient functional on the common torus of the four charts -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

theorem independent : LinearIndependent k monomial := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨b, hb⟩ := s.exists_ge
  let d : s → (Fin 2 →₀ ℕ) := fun i ↦ Finsupp.equivFunOnFinite.symm
    ![(i.val.1 - b.1).toNat, (i.val.2 - b.2).toNat]
  have shift (i : s) : ((d i 0 : ℤ), (d i 1 : ℤ)) = i.val - b := by
    change (((i.val.1 - b.1).toNat : ℤ), ((i.val.2 - b.2).toNat : ℤ)) = _
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hb i i.property).1),
      Int.toNat_of_nonneg (sub_nonneg.mpr (hb i i.property).2)]
    rfl
  have inj : Function.Injective d := by
    intro i j h
    apply Subtype.ext
    suffices i.val - b = j.val - b from sub_left_inj.mp this
    rw [← shift i, ← shift j, h]
  let f := (MvPolynomial.aeval surfaceCoordinates (R := k)).toLinearMap
  have lin := ((MvPolynomial.basisMonomials (Fin 2) k).linearIndependent.comp d inj).map'
    f (LinearMap.ker_eq_bot.mpr surfaceCoordinates_independent)
  rw [linearIndependent_iff'] at lin ⊢
  intro u g eq i hi
  apply lin u g _ i hi
  rw [← mul_zero (monomial (-b)), ← eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change g j • MvPolynomial.aeval surfaceCoordinates (MvPolynomial.monomial (d j) (1 : k)) =
    monomial (-b) * (g j • monomial j.val)
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two, mul_smul_comm, ← monomial_mul, add_comm, ← sub_eq_add_neg, ← shift j]
  simp [monomial, surfaceCoordinates]

private def pick := (Finsupp.lapply (R := k) (M := k) ((-1, -1) : Lattice)).comp independent.repr

/-- Extend the Laurent coefficient arbitrarily off the Laurent subalgebra. -/
def coeff : K →ₗ[k] k := pick.exists_extend.choose

theorem coeff_monomial (v : Lattice) :
    coeff (monomial v) = if v = (-1, -1) then 1 else 0 := by
  let x : Submodule.span k (Set.range monomial) :=
    ⟨monomial v, Submodule.subset_span ⟨v, rfl⟩⟩
  have e : coeff (monomial v) = pick x :=
    DFunLike.congr_fun pick.exists_extend.choose_spec x
  rw [e]
  change independent.repr x (-1, -1) = _
  rw [independent.repr_eq_single v x rfl, Finsupp.single_apply]

def top : k →ₗ[ell] ell := pBasis.coord (4, 4)

theorem top_pow (a b : ℕ) (ha : a < 5) (hb : b < 5) (h : a < 4 ∨ b < 4) :
    top (c 0 ^ a * c 1 ^ b) = 0 := by
  let i : Fin 5 × Fin 5 := (⟨a, ha⟩,⟨b, hb⟩)
  have ne : i ≠ (4, 4) := by
    intro e
    have e1 : a = 4 := congrArg (fun z : Fin 5 × Fin 5 ↦ z.1.val) e
    have e2 : b = 4 := congrArg (fun z : Fin 5 × Fin 5 ↦ z.2.val) e
    omega
  change top (pMonomial i) = 0
  rw [← pBasis_apply]
  rw [top, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right ne]

theorem top_partial (j : Fin 2) (a : k) : top (coeffDeriv j a) = 0 := by
  have aux (i : Fin 5 × Fin 5) : top (coeffDeriv j (pBasis i)) = 0 := by
    rw [pBasis_apply, pMonomial, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.leibniz_pow, coeffDeriv_c, coeffDeriv_c]
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_add,
        show (0 : Fin 2) ≠ 1 by decide, smul_zero]
      trans top (i.1.val • (c 0 ^ (i.1.val - 1) * c 1 ^ i.2.val))
      · simp only [nsmul_eq_mul]; ring_nf
      rw [map_nsmul, top_pow _ _ (by omega) (by omega) (by omega), smul_zero]
    · simp only [Fin.mk_one, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero,
        show (1 : Fin 2) ≠ 0 by decide, smul_zero]
      trans top (i.2.val • (c 0 ^ i.1.val * c 1 ^ (i.2.val - 1)))
      · simp only [nsmul_eq_mul]; ring_nf
      rw [map_nsmul, top_pow _ _ (by omega) (by omega) (by omega), smul_zero]
  rw [← pBasis.sum_repr a, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  let r := pBasis.repr a i
  change top (coeffDeriv j ((r : k) * pBasis i)) = 0
  rw [Derivation.leibniz, coeffDeriv_ell, smul_zero, add_zero]
  change top (r • coeffDeriv j (pBasis i)) = 0
  rw [map_smul, aux, smul_zero]

end
end Surfaces.Eff.OrderFive.Residue
