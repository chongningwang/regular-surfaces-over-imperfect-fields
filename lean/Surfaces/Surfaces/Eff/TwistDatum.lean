/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RationalParameter
public import Surfaces.Eff.AlphaFormula
public import TauCeti.AlgebraicGeometry.CartierDivisor.Principal

/-! # Rational and local equations of a torsion line

Write $L^{-1}=\mathcal O(D)$ with $pD=\mathrm{div}(a)$. For a local
equation $u$ of $D$ the generator $1/u$ of the inverse line has p-th
power $a/u^p$ in the chosen trivialization.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open TauCeti.AlgebraicGeometry.Scheme Scheme.CartierDivisor

namespace Twist

variable {X : Scheme.{u}} [IsIntegral X] {p : ℕ} {L : LineBundleClass X}

structure Datum (p : ℕ) (L : LineBundleClass X) where
  D : Scheme.CartierDivisor X
  rep : D.toLineBundleClass = L⁻¹
  a : X.functionFieldˣ
  eq : Scheme.principalCartierDivisor X a = p • D

theorem datum (hp : L ^ p = 1) : Nonempty (Datum p L) := by
  obtain ⟨D, rep⟩ := toLineBundleClass_surjective L⁻¹
  have triv : (p • D).toLineBundleClass = 1 := by
    rw [cartier_nsmul, rep, inv_pow, hp, inv_one]
  obtain ⟨a, e⟩ := toLineBundleClass_eq_one_iff.mp triv
  exact ⟨D, rep, a, e⟩

namespace Datum

variable (d : Datum p L)

theorem frame (x : X) :
    ∃ (U : X.Opens) (hx : x ∈ U) (_ : IsAffineOpen U)
      (u : X.functionFieldˣ) (r : Γ(X, U)ˣ),
      let _ : Nonempty U := ⟨⟨x, hx⟩⟩
      (∀ y ∈ U, d.D.IsLocalEquationAt y u) ∧
        X.germToFunctionField U r.val * (u : X.functionField) ^ p = d.a := by
  obtain ⟨u, hu⟩ := exists_isLocalEquationAt d.D x
  obtain ⟨V, hv, e⟩ := isLocalEquationAt_iff.mp hu
  have : Nonempty V := ⟨⟨x, hv⟩⟩
  obtain ⟨U, aff, mem, le⟩ := exists_isAffineOpen_mem_and_subset hv
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  have loc := rationalUnitClass_eq_of_le le e
  have he : rationalUnitClass X U (Additive.ofMul d.a) =
      rationalUnitClass X U (Additive.ofMul (u ^ p)) := by
    rw [← principalCartierDivisor_restrict, d.eq, ofMul_pow, map_nsmul, loc]
    simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_nsmul]
  obtain ⟨r, hr⟩ := (rationalUnitClass_eq_rationalUnitClass_iff X U _ _).mp he
  refine ⟨U, mem, aff, u, r, fun y hy ↦ isLocalEquationAt_of_rationalUnitClass_eq loc hy, ?_⟩
  have E := congrArg Units.val hr
  rwa [Units.val_mul, regularUnitToFunctionField_apply, Units.val_pow_eq_pow_val] at E

end Datum

end Twist

end Surfaces.Eff
