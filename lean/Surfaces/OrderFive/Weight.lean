/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.Upper

/-! # The residue witness has Euler weight four -/

open Red61 Red61.Fields Red61.Charts Red61.Contraction Red61.AffineGluing
open Red61.LocalCoordinates Eff SurfaceLib.LineBundle
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.OrderFive.Weight

noncomputable section
set_option backward.isDefEq.respectTransparency false


open Residue

def scale : L := (x3 0) ^ 4

theorem scale_ne : scale ≠ 0 := by
  have h : (x3 0 : K) = q₁ := ConeRing.invariantCoordinates_coe 0
  exact pow_ne_zero 4 fun e ↦ q₁_ne (by rw [← h, e]; rfl)

theorem nu (a : YIdx) : (yFunctionFieldEquiv (ν a) : L) = ψ a * scale := by
  apply Subtype.ext
  change yFieldAmbientMap (ν a) = _
  rw [ν_embed, scale, Subfield.coe_mul,
    show (↑(x3 0 ^ 4) : K) = (x3 0 : K)^4 from map_pow L.subtype _ _,
    show (x3 0 : K) = q₁ from ConeRing.invariantCoordinates_coe 0]

theorem weight_scale : invariantEuler scale = scale := by
  apply Subtype.ext
  change euler (↑(x3 0 ^ 4) : K) = ↑(x3 0 ^ 4)
  rw [show (↑(x3 0 ^ 4) : K) = (x3 0 : K)^4 from map_pow L.subtype _ _,
    show (x3 0 : K) = q₁ from ConeRing.invariantCoordinates_coe 0,
    Derivation.leibniz_pow, euler_special_coordinate, smul_eq_mul, nsmul_eq_mul]
  norm_num
  have h : (5 : K) = 0 := CharP.cast_eq_zero K 5
  linear_combination -q₁^4 * h

theorem weight_witness : invariantEuler witness = -witness := by
  have br (x : K) : euler (delta x) = delta (euler x) + delta x := by
    have e : euler (delta x) - delta (euler x) = delta x :=
      Derivation.congr_fun euler_bracket_delta x
    exact sub_eq_iff_eq_add'.mp e
  have z : euler seed = 0 := by
    have s : seed = c₁^4 * c₂^4 * (t⁻¹ * w⁻¹) := by
      simp [seed, pMonomial, monomial, includeK_c, c₁, c₂]
    rw [s]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv,
      euler_c₁, euler_c₂, euler_t, euler_w, smul_eq_mul, nsmul_eq_mul]
    have ht : t ≠ 0 := coord_nonzero 2
    have hw : w ≠ 0 := coord_nonzero 3
    have h : (5 : K) = 0 := CharP.cast_eq_zero K 5
    field_simp
    linear_combination -(c₁^4*c₂^4)*h
  apply Subtype.ext
  change euler (delta (delta (delta (delta seed)))) = -delta (delta (delta (delta seed)))
  simp only [br, z, map_add, map_zero]
  have h : (5 : K) = 0 := CharP.cast_eq_zero K 5
  linear_combination delta (delta (delta (delta seed))) * h

theorem invariant : witness * scale ∈ M := by
  change invariantEuler _ = 0
  apply Subtype.ext
  change euler ((witness : K) * (scale : K)) = 0
  have a : euler (witness : K) = -(witness : K) := congrArg L.subtype weight_witness
  have b : euler (scale : K) = (scale : K) := congrArg L.subtype weight_scale
  rw [Derivation.leibniz, a, b, smul_eq_mul, smul_eq_mul]
  ring

end
end Surfaces.Eff.OrderFive.Weight
