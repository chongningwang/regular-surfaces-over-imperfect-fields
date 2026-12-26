/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.DirectImageValue

/-! # Comparing maps from the determinant by their generic ratio -/

open Red61 Red61.Fields Red61.Charts Red61.Contraction Red61.AffineGluing
open Red61.LocalCoordinates Eff SurfaceLib.LineBundle
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.OrderFive.Weight

noncomputable section
set_option backward.isDefEq.respectTransparency false


private local instance : CommRing S.functionField :=
  (inferInstance : Field S.functionField).toCommRing
private local instance : CommRing Y.functionField :=
  (inferInstance : Field Y.functionField).toCommRing
private local instance : Algebra ell S.functionField := functionFieldAlgebra ell sToBase
private local instance : Algebra ell Y.functionField := functionFieldAlgebra ell yToBase

variable (p : yTop ⟶ A)

theorem ratio : ∃ c : L, ∀ (x : S) (m : stalk (rho x)), output p x m = c * val _ m := by
  let η := genericPoint S
  obtain ⟨g, gen, _, _, ne⟩ := generator η
  let c := output p η g / val _ g
  have eq (m : stalk (rho η)) : output p η m = c * val _ m := by
    obtain ⟨a, rfl⟩ := gen m
    rw [val_smul, output_mul, mul_left_comm c, show c * val _ g = _ from div_mul_cancel₀ _ ne]
  refine ⟨c, fun x m ↦ ?_⟩
  obtain ⟨V, hx, s, rfl⟩ := (modulePresheafAbPresheaf Y yTop.val).exists_germ_eq m
  have : Nonempty (rho ⁻¹ᵁ V) := ⟨⟨x, hx⟩⟩
  have he : rho η ∈ V := Scheme.genericPoint_mem (rho ⁻¹ᵁ V)
  exact (output_germ p x V hx s).trans ((output_germ p η V he s).symm.trans
    ((eq _).trans (congrArg (c * ·) (same V _ _ he hx s))))

theorem ratio_unit (hp : p ≠ 0) :
    ∃ c : L, (∀ (x : S) (m : stalk (rho x)), output p x m = c * val _ m) ∧
      c ≠ 0 ∧ ∀ x, c⁻¹ ∈ (sf x).range := by
  obtain ⟨c, e⟩ := ratio p
  have h (x : S) : c ∈ (sf x).range := by
    obtain ⟨g, _, _, hi, ne⟩ := generator x
    have a : output p x g ∈ (sf x).range := ⟨_, rfl⟩
    rw [e] at a
    simpa only [mul_assoc, mul_inv_cancel₀ ne, mul_one] using (sf x).range.mul_mem a hi
  obtain ⟨r, hr⟩ := section_of_regular ⊤ c fun x _ ↦ h x
  have ne : c ≠ 0 := by
    intro hz
    apply hp
    ext V s
    change p.app V s = (0 : Γ(S, rho ⁻¹ᵁ V))
    rcases (rho ⁻¹ᵁ V).carrier.eq_empty_or_nonempty with a|a
    · have : Subsingleton Γ(S, rho ⁻¹ᵁ V) :=
        CommRingCat.subsingleton_of_isTerminal (S.sheaf.isTerminalOfEqEmpty (SetLike.ext' a))
      exact Subsingleton.elim (α := Γ(S, rho ⁻¹ᵁ V)) _ _
    have : Nonempty (rho ⁻¹ᵁ V) := a.to_subtype
    obtain ⟨x, hx⟩ := a
    have b := output_germ p x V hx s
    rw [e, hz, zero_mul] at b
    exact S.germToFunctionField_injective _ (sFunctionFieldEquiv.injective
      (b.symm.trans (map_zero (rat (rho ⁻¹ᵁ V))).symm))
  obtain ⟨d, rfl⟩ := s_globalScalarMap_bijective.surjective r
  have hd : d ≠ 0 := fun z ↦ ne (by rw [← hr, z, map_zero, map_zero])
  have hu := (isUnit_iff_ne_zero.mpr hd).map (globalScalarMap ell sToBase)
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have eq : c⁻¹ = rat ⊤ v := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hr, ← map_mul, hv, map_one]
  exact ⟨c, e, ne, fun x ↦ eq.symm ▸ germ_regular v x trivial⟩

end
end Surfaces.Eff.OrderFive.Weight
