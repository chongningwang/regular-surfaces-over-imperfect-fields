/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AntiFrobenius
public import Surfaces.Eff.CyclotomicAddition

/-! # The two prime-to-characteristic kernels in Example 8.4 -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj


namespace Elliptic

variable {k : Type} [Field k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

open WeierstrassCurve.Projective

/-- The anti-fixed subgroup of the characteristic-two cubic is μ₃. -/
theorem kernel_three (k : Type) [Field k] [CharP k 2] : HasKernel (extend three k) 3 := by
  obtain ⟨F, hF⟩ := power_map three (ZMod.castHom (dvd_refl 2) k)
  refine (muThree k).certify (W := base three k) (F * 𝟙 _) ?_ ?_ ?_ ?_
  · apply Param.realize
    intro R _ _ _ t ht
    have := charP_of_injective_ringHom (algebraMap k R).injective 2
    refine ⟨?_, 1, isUnit_one⟩
    simp [equation_iff, coeff, base, three, muThree]
    grind only
  · intro R _ _ _ a b s t _ ht ha hb
    have := charP_of_injective_ringHom (algebraMap k R).injective 2
    have u : IsUnit t := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (ht.symm ▸ isUnit_one)
    exact ha.add_scaled hb _ u rfl (addThree s t)
  · intro R _ _ _ a s t _ _ hs ht
    have e := congrFun (hs.same ht 1 rfl rfl) 0
    exact sub_left_inj.mp (show s - 1 = t - 1 from e)
  · intro R _ _ _ a
    have := charP_of_injective_ringHom (algebraMap k R).injective 2
    rw [MonObj.comp_mul, Category.comp_id, mul_eq_one_iff_eq_inv]
    constructor
    · intro h
      rcases At.charts a with ⟨x, y, ha⟩ | ⟨x, z, ha, hz⟩
      · have hf := hF ha
        rw [h] at hf
        obtain ⟨hx, hy⟩ := ha.affine_anti hf
        have eq := ha.equation
        simp [equation_iff, coeff, base, three, negY] at eq hy
        have t : y ^ 3 = 1 := by grind only
        have u : IsUnit y := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (t.symm ▸ isUnit_one)
        refine ⟨y, t, ha.rescale u ?_⟩
        funext j
        fin_cases j <;> simp [muThree] <;> grind only
      · have hf := hF ha
        rw [h] at hf
        rw [ha.infinity hz (by decide : 1 < 2) hf]
        exact ⟨1, one_pow _, by simpa [muThree] using (At.one (W := base three k) (R := R))⟩
    · rintro ⟨t, ht, ha⟩
      have u : IsUnit t := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (ht.symm ▸ isUnit_one)
      have hy : IsUnit ((coeff (base three k) R).neg ((muThree k).point t) 1) := by
        convert u using 1
        simp [neg, negY, coeff, base, three, muThree]
        grind only
      apply ((hF ha).eq (ha.inv hy)).mpr
      refine ⟨u.unit ^ 2, ?_⟩
      funext j
      fin_cases j <;> simp [neg, negY, coeff, base, three, muThree, Units.smul_def] <;> grind only

private theorem signs [IsLocalRing R] [CharP R 3] {t : R} (ht : t ^ 2 = 1) :
    t = 1 ∨ t = -1 := by
  have e : (t - 1) * (t + 1) = 0 := by grind only
  have u : IsUnit ((t - 1) + -(t + 1)) := by
    rw [show (t - 1) + -(t + 1) = 1 by grind only]
    exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add u with h | h
  · exact .inr (eq_neg_of_add_eq_zero_left (h.mul_right_eq_zero.mp e))
  · have v : IsUnit (t + 1) := by simpa using h.neg
    exact .inl (sub_eq_zero.mp (v.mul_left_eq_zero.mp e))

variable [CharP k 3] [CharP R 3]

private theorem at_minus {a : SpecOver k R ⟶ model (base six k)}
    (h : At a ((muTwo k).point (-1))) : At a ![1, 0, 1] := by
  have e : (-1 : R) - 1 = 1 := by grind only
  simpa [muTwo, e] using h

omit [CharP R 3] in
private theorem two_inv {a : SpecOver k R ⟶ model (base six k)}
    (h : At a ![1, 0, 1]) : a = a⁻¹ := by
  apply h.unique
  simpa [neg, negY, coeff, base, six] using (h.inv (i := 2) isUnit_one)

private theorem translate_two {a b : SpecOver k R ⟶ model (base six k)}
    (ha : At a ![-1, 1, 1]) (hb : At b ![0, 1, 1]) : At (a * b⁻¹) ![1, 0, 1] := by
  have hn : At b⁻¹ ![0, -1, 1] := by
    simpa [neg, negY, coeff, base, six] using (hb.inv (i := 2) isUnit_one)
  have e : (coeff (base six k) R).dblAddXYZ ![-1, 1, 1] ![0, -1, 1] =
      (-1 : R) • ![1, 0, 1] := by
    funext j
    fin_cases j <;> simp [coeff, base, six, dblAddX, dblAddY, dblAddZ] <;> grind only
  have u : IsUnit ((coeff (base six k) R).dblAddXYZ ![-1, 1, 1] ![0, -1, 1] 2) := by
    rw [e]
    exact isUnit_one.neg.mul isUnit_one
  exact (ha.add hn u).rescale isUnit_one.neg e

private theorem translated_sections (t : R) (ht : t ^ 2 = 1) :
    (coeff (base six k) R).Equation ![1 - t, 1, 1] ∧
    (coeff (base six k) R).Equation ![0, 1, 1] := by
  simp [equation_iff, coeff, base, six]
  grind only

-- Translate by (0,1) so both sections have Z = 1 on the universal test ring.
private theorem two_points (k : Type) [Field k] [CharP k 3] :
    (muTwo k).Realized (base six k) 2 := by
  have := charP_of_injective_ringHom (algebraMap k (Mu.Ring k 2)).injective 3
  obtain ⟨eq, eq'⟩ := translated_sections (k := k) _ (Mu.coord_pow k 2)
  obtain ⟨j, hj⟩ := At.exists_point eq (i := 2) isUnit_one
  obtain ⟨p, hp⟩ := At.exists_point eq' (i := 2) isUnit_one
  refine ⟨j * p⁻¹, ?_⟩
  intro R _ _ _ s
  have := charP_of_injective_ringHom (algebraMap k R).injective 3
  rw [MonObj.comp_mul, GrpObj.comp_inv]
  have h : At (s ≫ j) ![1 - Mu.scalar s, 1, 1] := by
    obtain ⟨g, rfl⟩ := Mu.present s
    rw [Mu.scalar_map]
    convert hj.map g using 1
    funext i
    fin_cases i <;> simp
  have h' : At (s ≫ p) ![0, 1, 1] := by
    obtain ⟨g, rfl⟩ := Mu.present s
    convert hp.map g using 1
    funext i
    fin_cases i <;> simp
  rcases signs (Mu.scalar_pow s) with e | e
  · rw [e, sub_self] at h
    rw [e, h.unique h', mul_inv_cancel]
    simpa [muTwo] using (At.one (W := base six k) (R := R))
  · rw [e, show (1 : R) - -1 = -1 by grind only] at h
    simpa [muTwo, e, show (-1 : R) - 1 = 1 by grind only] using translate_two h h'

/-- The anti-fixed subgroup of the characteristic-three cubic is μ₂. -/
theorem kernel_two (k : Type) [Field k] [CharP k 3] : HasKernel (extend six k) 2 := by
  obtain ⟨F, hF⟩ := power_map six (ZMod.castHom (dvd_refl 3) k)
  refine (muTwo k).certify (W := base six k) (F * 𝟙 _) ?_ ?_ ?_ ?_
  · exact two_points k
  · intro R _ _ _ a b s t hs ht ha hb
    have := charP_of_injective_ringHom (algebraMap k R).injective 3
    rcases signs hs with rfl | rfl
    · have e := ha.zero_iff.mpr (by simp [muTwo])
      rwa [e, one_mul, one_mul]
    rcases signs ht with rfl | rfl
    · have e := hb.zero_iff.mpr (by simp [muTwo])
      rwa [e, mul_one, mul_one]
    have e : a = b⁻¹ := (ha.unique hb).trans (two_inv (at_minus hb))
    rw [e, inv_mul_cancel, neg_mul_neg, one_mul]
    simpa [muTwo] using (At.one (W := base six k) (R := R))
  · intro R _ _ _ a s t hs ht ha hb
    obtain ⟨u, e⟩ := (ha.eq hb).mp rfl
    have x := congrFun e 0
    have y := congrFun e 1
    simp [muTwo, Units.smul_def] at x y
    grind only
  · intro R _ _ _ a
    have := charP_of_injective_ringHom (algebraMap k R).injective 3
    rw [MonObj.comp_mul, Category.comp_id, mul_eq_one_iff_eq_inv]
    constructor
    · intro h
      rcases At.charts a with ⟨x, y, ha⟩ | ⟨x, z, ha, hz⟩
      · have hf := hF ha
        rw [h] at hf
        obtain ⟨hx, hy⟩ := ha.affine_anti hf
        have eq := ha.equation
        simp [equation_iff, coeff, base, six, negY] at eq hy
        refine ⟨-1, by simp, ?_⟩
        have e : (-1 : R) - 1 = 1 := by grind only
        have ex : x = 1 := by grind only
        have ey : y = 0 := by grind only
        simpa [muTwo, ex, ey, e] using ha
      · have hf := hF ha
        rw [h] at hf
        rw [ha.infinity hz (by decide : 1 < 3) hf]
        exact ⟨1, one_pow _, by simpa [muTwo] using (At.one (W := base six k) (R := R))⟩
    · rintro ⟨t, ht, ha⟩
      rcases signs ht with rfl | rfl
      · rw [ha.zero_iff.mpr (by simp [muTwo]), inv_one]
        have e := hF (At.one (R := R) (W := base six k))
        exact e.zero_iff.mpr (by simp)
      · have p := at_minus ha
        refine Eq.trans ((hF p).unique ?_) (two_inv p)
        convert p using 1
        funext j
        fin_cases j <;> simp

end Elliptic

end Surfaces.Eff
