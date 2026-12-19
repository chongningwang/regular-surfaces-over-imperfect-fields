/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ScaleAction
public import Surfaces.Eff.PlaneParameters

/-! # Fixed singular points on the four covers in the examples
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

noncomputable section

namespace Binary

variable {k : Type u} [Field k] (D : Binary k)

/-- Scaling x has order dividing the exponent of x in the affine equation. -/
@[expose] def scaleX : D.Scaling D.e := ⟨1, 0, rfl, by simp, by simp⟩

@[expose] def scaleY : D.Scaling D.r := ⟨0, 1, rfl, by simp, by simp⟩

theorem centerX (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L]
    (hc : CharP k D.r) (he : 1 < D.e) :
    ∃ f : D.Chart 0 →ₐ[k] L, D.scaleX.Center f := by
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k L D.b) D.pos
  have h : t ^ D.r = Polynomial.aeval (0 : L) (D.branch 0) := by
    rw [zero, zero_pow (Nat.zero_lt_of_lt he).ne', mul_zero, zero_add, e]
  refine ⟨D.point 0 0 t h, ⟨he, Or.inl (D.point_x ..)⟩, ⟨D.hr, Or.inr ?_⟩,
    Or.inr (D.point_x ..), Or.inl rfl⟩
  exact charP_of_injective_ringHom (algebraMap k L).injective _

theorem cusp_centerY [CharP k 3] (s : k) (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L] :
    ∃ f : (cusp s).Chart 0 →ₐ[k] L, (cusp s).scaleY.Center f := by
  obtain ⟨x, e⟩ := IsAlgClosed.exists_pow_nat_eq (-algebraMap k L s) (by decide : 0 < 3)
  have h : (0 : L) ^ (cusp s).r = Polynomial.aeval x ((cusp s).branch 0) := by
    rw [zero]
    simp [cusp, e]
  exact ⟨(cusp s).point 0 x 0 h, ⟨by change 1 < 3; decide, Or.inr
    (charP_of_injective_ringHom (algebraMap k L).injective 3)⟩,
    ⟨(cusp s).hr, Or.inl ((cusp s).point_y ..)⟩, Or.inl rfl,
    Or.inr ((cusp s).point_y ..)⟩

/-- The regular curve over k with its action and a geometric fixed singular point. -/
structure Model (k : Type u) [Field k] (n : ℕ) where
  data : Binary k
  regular : data.Parameters
  weights : data.Scaling n
  center : ∃ f : data.Chart 0 →ₐ[k] AlgebraicClosure k, weights.Center f

end Binary

end

end Surfaces.Eff
