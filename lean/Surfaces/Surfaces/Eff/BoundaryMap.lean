/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BoundaryProducts

/-! # Recovering the common boundary map from the character equation -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped TensorProduct CategoryTheory.MonObj

namespace Surfaces.Eff.Binary

universe u
open LineFrame Scaling

variable {k : Type u} [Field k] {D : Binary k} {n : ℕ}

section

variable {R : Type u} [CommRing R] [Algebra k R] {V : Type u} [AddCommGroup V] [Module R V]

private theorem extend_value {W : Type u} [AddCommGroup W] [Module k W]
    {a : W} (ha : a ≠ 0) (x : V) :
    ∃ F : R ⊗[k] W →ₗ[R] V, x = F ((1 : R) ⊗ₜ[k] a) := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k ha
  refine ⟨(LinearMap.liftBaseChange R ((Algebra.linearMap k R).comp l)).smulRight x, ?_⟩
  simp [hl]

theorem BoundaryPair.of_weight {w : D.Scaling n} {s : Rˣ} {h : s ^ n = 1} {x y : V}
    (hy : y = (s⁻¹).val • x) : BoundaryPair w s h x y := by
  obtain ⟨F, hx⟩ := extend_value (k := k) (R := R) D.gapClass_ne x
  refine ⟨F, hx, ?_⟩
  intro g hg
  obtain ⟨g', hg', he⟩ := (w.trace_iff s h s).mpr
    ((w.gap_inv _ h).trans (w.determinant _)).symm
  have ee : g = g' := by
    have e := (hg 0).trans (hg' 0).symm
    apply D.overlap_ext
    · simpa only [AlgHom.comp_apply, inc_x_zero] using DFunLike.congr_fun e (D.x 0)
    · simpa only [AlgHom.comp_apply, inc_y_zero] using DFunLike.congr_fun e (D.y 0)
  rw [hy, hx, ee, ← he, LinearMap.map_smul, ← mul_smul, Units.inv_mul, one_smul]

end

end Surfaces.Eff.Binary
