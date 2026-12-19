/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveTrace
public import Surfaces.Eff.CurveSpace
public import Surfaces.Eff.AlphaFormula

/-! # Genus drop to zero in a height-one extension of constants

The canonical line on the normalization is a (p−1)-st power. The
field of global functions can be larger than the new base field.
Its degree divides every line bundle degree, so it cancels in the
comparison with the canonical degree.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules Scheme.CartierDivisor Canonical

namespace GenusDrop

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  [Y.IsCurveOver k] [IsNormalScheme Y] {p : ℕ}

theorem restriction (hp : 1 < p) (zero : Scheme.genus k Y = 0)
    {ω : InvertibleSheaf Y} (can : DualizingAt k Y 1 ω.obj)
    {M : LineBundleClass Y} (eq : mk ω = M ^ (p - 1)) : p = 2 ∨ p = 3 := by
  have d := can.degree
  obtain ⟨m, hm⟩ := constants_dvd_degree (k := k) M
  rw [eq, degree_pow, hm, zero, Nat.cast_zero, zero_sub] at d
  have e : (↑(p - 1) : ℤ) ∣ 2 := by
    refine ⟨-m, ?_⟩
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (curve_h0_positive k Y).ne')
    linear_combination d
  have t : p - 1 ∣ 2 := Int.natCast_dvd_natCast.mp (by norm_num; exact e)
  have := Nat.le_of_dvd (by decide : 0 < 2) t
  omega

variable [IsNoetherian Y]
  [∀ y : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (y : Y))]

theorem divisor (hp : 1 < p) (zero : Scheme.genus k Y = 0)
    {D C : SchemeWeilDivisor Y} {u : Additive Y.functionFieldˣ}
    (can : DualizingAt k Y 1 D.sheaf) (corr : D + (p - 1) • C = (orders Y).principalDivisor u) :
    p = 2 ∨ p = 3 := by
  obtain ⟨Q, rfl, -⟩ := curve_cartier k C
  let W := Scheme.principalCartierDivisor Y u.toMul + (p - 1) • (-Q)
  have h : W.toWeilDivisor = D := by
    unfold W
    rw [← toWeilDivisorHom_apply, map_add, map_nsmul, map_neg,
      toWeilDivisorHom_apply, toWeilDivisorHom_apply, toWeilDivisor_principalCartierDivisor,
      ← corr, smul_neg, add_neg_cancel_right]
  obtain ⟨ω, eq⟩ := mk_surjective W.toLineBundleClass
  obtain ⟨e⟩ := toLineBundleClass_eq_mk_iff.mp eq.symm
  have i := Normal.sheafIsoToWeilDivisor W
  rw [h] at i
  apply restriction hp zero (can.iso (e.symm ≪≫ i)) (M := (-Q).toLineBundleClass)
  rw [eq, show W = _ from rfl, toLineBundleClass_add,
    toLineBundleClass_principalCartierDivisor, one_mul, cartier_nsmul]

end GenusDrop

end Surfaces.Eff
