/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Scaling

/-! # Scaling respects the change of coordinates at infinity
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

noncomputable section

namespace Binary.Scaling

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {D : Binary k} {n : ℕ} (w : Scaling D n) (i : Fin 2)

theorem transition (s : Rˣ) (h : s ^ n = 1) (f : D.Overlap →ₐ[k] R) :
    ∃ g : D.Overlap →ₐ[k] R,
      g.comp (D.inc 0) = w.move 0 s h (f.comp (D.inc 0)) ∧
      g.comp (D.inc 1) = w.move 1 s h (f.comp (D.inc 1)) := by
  let t := Units.map f.toMonoidHom D.u
  have e : w.move 0 s h (f.comp (D.inc 0)) (D.x 0) = (s ^ w.wx * t).val := by
    simp only [move_x, α, ite_true, AlgHom.comp_apply, inc_x_zero]
    rfl
  obtain ⟨g, hg, _⟩ := D.extend_zero _ _ e
  have et : Units.map g.toMonoidHom D.u = s ^ w.wx * t := by
    apply Units.ext
    rw [← e, ← hg, AlgHom.comp_apply, inc_x_zero]
    rfl
  have ev : g D.v = (s ^ w.wy).val * f D.v := by
    simpa [β] using DFunLike.congr_fun hg (D.y 0)
  have eg : g (D.u⁻¹).val = ((s ^ w.wx)⁻¹).val * f (D.u⁻¹).val := by
    change (Units.map g.toMonoidHom D.u⁻¹).val =
      _ * (Units.map f.toMonoidHom D.u⁻¹).val
    rw [map_inv, et, mul_inv, Units.val_mul, map_inv]
  refine ⟨g, hg, D.point_ext 1 ?_ ?_⟩
  · simp only [AlgHom.comp_apply, inc_x_one, move_x, eg, α, one_ne_zero, ite_false]
  · simp only [AlgHom.comp_apply, inc_y_one, map_mul, map_pow, move_y, eg, ev, β,
      one_ne_zero, ite_false, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow]
    ring

end Binary.Scaling

end

end Surfaces.Eff
