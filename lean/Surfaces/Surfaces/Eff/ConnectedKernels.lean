/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CyclotomicAddition

/-! # The connected kernels in rows (a) and (d) of Example 8.4 -/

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

/-- On the binary quartic row, the square of Frobenius has kernel μ₄. -/
theorem kernel_four (k : Type) [Field k] [CharP k 2] : HasKernel (extend four k) 4 := by
  obtain ⟨F, hF⟩ := power_map four (ZMod.castHom (dvd_refl 2) k)
  refine (muFour k).certify (W := base four k) (F ≫ F) ?_ ?_ ?_ ?_
  · apply Param.realize
    intro R _ _ _ t ht
    have := charP_of_injective_ringHom (algebraMap k R).injective 2
    refine ⟨?_, 1, isUnit_one⟩
    simp [equation_iff, coeff, base, four, muFour]
    grind only
  · intro R _ _ _ a b s t hs ht ha hb
    have := charP_of_injective_ringHom (algebraMap k R).injective 2
    have u : IsUnit t := (isUnit_pow_iff (by decide : 4 ≠ 0)).mp (ht.symm ▸ isUnit_one)
    exact ha.add_scaled hb _ u rfl (addFour s t hs ht)
  · intro R _ _ _ a s t _ _ hs ht
    have e := congrFun (hs.same ht 1 rfl rfl) 0
    exact sub_left_inj.mp (show s - 1 = t - 1 from e)
  · intro R _ _ _ a
    have := charP_of_injective_ringHom (algebraMap k R).injective 2
    rw [← Category.assoc]
    constructor
    · intro h
      rcases At.charts a with ⟨x, y, ha⟩ | ⟨x, z, ha, _⟩
      · have e := ((hF (hF ha)).zero_iff.mp h).2
        simp at e
      · obtain ⟨hx, hz⟩ := (hF (hF ha)).zero_iff.mp h
        have eq := ha.equation
        simp [equation_iff, coeff, base, four] at eq
        change (x ^ 2) ^ 2 = 0 at hx
        change (z ^ 2) ^ 2 = 0 at hz
        have w : z = x ^ 3 := by grind only
        refine ⟨x + 1, by grind only, ?_⟩
        simpa [muFour, w] using ha
    · rintro ⟨t, ht, ha⟩
      apply (hF (hF ha)).zero_iff.mpr
      simp [muFour]
      grind only

/-- On the ternary cubic row, Frobenius has kernel μ₃. -/
theorem kernel_inf (k : Type) [Field k] [CharP k 3] : HasKernel (extend six k) 3 := by
  obtain ⟨F, hF⟩ := power_map six (ZMod.castHom (dvd_refl 3) k)
  refine (muInf k).certify (W := base six k) F ?_ ?_ ?_ ?_
  · apply Param.realize
    intro R _ _ _ t ht
    have := charP_of_injective_ringHom (algebraMap k R).injective 3
    refine ⟨?_, 1, isUnit_one⟩
    simp [equation_iff, coeff, base, six, muInf]
    grind only
  · intro R _ _ _ a b s t hs ht ha hb
    have := charP_of_injective_ringHom (algebraMap k R).injective 3
    have nil : IsNilpotent ((s - s ^ 2) ^ 2 * (t - t ^ 2) ^ 2) := ⟨2, by grind only⟩
    exact ha.add_scaled hb _ nil.isUnit_one_sub rfl (addInf s t hs ht)
  · intro R _ _ _ a s t hs ht ha hb
    have := charP_of_injective_ringHom (algebraMap k R).injective 3
    have e := congrFun (ha.same hb 1 rfl rfl) 0
    change s - s ^ 2 = t - t ^ 2 at e
    grind only
  · intro R _ _ _ a
    have := charP_of_injective_ringHom (algebraMap k R).injective 3
    constructor
    · intro h
      rcases At.charts a with ⟨x, y, ha⟩ | ⟨x, z, ha, _⟩
      · have e := ((hF ha).zero_iff.mp h).2
        simp at e
      · obtain ⟨hx, hz⟩ := (hF ha).zero_iff.mp h
        have eq := ha.equation
        simp [equation_iff, coeff, base, six] at eq
        change x ^ 3 = 0 at hx
        change z ^ 3 = 0 at hz
        have w : z = 0 := by grind only
        let t := 1 - x - x ^ 2
        have e : t - t ^ 2 = x := by unfold t; grind only
        refine ⟨t, by unfold t; grind only, ?_⟩
        simpa [muInf, w, e] using ha
    · rintro ⟨t, ht, ha⟩
      apply (hF ha).zero_iff.mpr
      simp [muInf]
      grind only

end Elliptic

end Surfaces.Eff
