/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryLaurent
public import Surfaces.Eff.LocalizationTest

/-! # Both affine charts localize to the same Laurent extension
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

noncomputable section

namespace Binary

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
  (D : Binary k) (i : Fin 2)

@[expose] def inc : D.Chart i →ₐ[k] D.Overlap :=
  if h : i = 0 then h.symm ▸ D.point 0 D.u.val D.v D.overlap_eq
  else (show i = 1 by omega).symm ▸
    D.point 1 (D.u⁻¹).val ((D.u⁻¹).val ^ D.d * D.v)
      (D.other_point 0 D.u D.v D.overlap_eq)

@[simp] theorem inc_x_zero : D.inc 0 (D.x 0) = D.u.val := by
  simp [inc]

@[simp] theorem inc_y_zero : D.inc 0 (D.y 0) = D.v := by
  simp [inc]

@[simp] theorem inc_x_one : D.inc 1 (D.x 1) = (D.u⁻¹).val := by
  simp [inc]

@[simp] theorem inc_y_one : D.inc 1 (D.y 1) = (D.u⁻¹).val ^ D.d * D.v := by
  simp [inc]

theorem inc_unit : IsUnit (D.inc i (D.x i)) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [inc_x_zero]; exact D.u.isUnit
  · rw [inc_x_one]; exact (D.u⁻¹).isUnit

theorem extend_zero (f : D.Chart 0 →ₐ[k] S) (s : Sˣ) (h : f (D.x 0) = s.val) :
    ∃! g : D.Overlap →ₐ[k] S, g.comp (D.inc 0) = f := by
  have e := D.relation 0 f
  rw [h] at e
  refine ⟨D.overlapPoint s (f (D.y 0)) e, D.point_ext 0 ?_ (by simp), ?_⟩
  · rw [AlgHom.comp_apply, inc_x_zero, overlapPoint_u, h]
  intro g hg
  apply D.overlap_ext
  · rw [overlapPoint_u, ← h, ← hg, AlgHom.comp_apply, inc_x_zero]
  · simpa using DFunLike.congr_fun hg (D.y 0)

theorem extend_one (f : D.Chart 1 →ₐ[k] S) (s : Sˣ) (h : f (D.x 1) = s.val) :
    ∃! g : D.Overlap →ₐ[k] S, g.comp (D.inc 1) = f := by
  have e := D.relation 1 f
  rw [h] at e
  let g := D.overlapPoint s⁻¹ ((s⁻¹).val ^ D.d * f (D.y 1)) (D.other_point 1 s _ e)
  have gu : g (D.u⁻¹).val = s.val := by
    have u : (Units.map g.toMonoidHom D.u) = s⁻¹ :=
      Units.ext (D.overlapPoint_u _ _ _)
    exact (Units.inv_unique (congrArg Units.val u)).trans (by rw [inv_inv])
  have fac : g.comp (D.inc 1) = f := by
    apply D.point_ext
    · rw [AlgHom.comp_apply, inc_x_one, gu, h]
    · rw [AlgHom.comp_apply, inc_y_one, map_mul, map_pow, gu]
      unfold g
      rw [overlapPoint_v, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  refine ⟨g, fac, fun r hr ↦ ?_⟩
  have ex : r (D.u⁻¹).val = g (D.u⁻¹).val := by
    simpa using DFunLike.congr_fun (hr.trans fac.symm) (D.x 1)
  apply D.overlap_ext
  · have eq : Units.map r.toMonoidHom D.u⁻¹ = Units.map g.toMonoidHom D.u⁻¹ :=
      Units.ext ex
    rw [map_inv, map_inv, inv_inj] at eq
    exact congrArg Units.val eq
  · apply (((D.u⁻¹).isUnit.map g).pow D.d).mul_right_inj.mp
    simpa only [AlgHom.comp_apply, inc_y_one, map_mul, map_pow, ex]
      using DFunLike.congr_fun (hr.trans fac.symm) (D.y 1)

theorem localization :
    let _ := (D.inc i).toRingHom.toAlgebra
    IsLocalization.Away (D.x i) D.Overlap := by
  apply localization_test (D.inc i) (D.x i) (D.inc_unit i)
  intro R _ _ f h
  fin_cases i
  · exact D.extend_zero f h.unit h.unit_spec.symm
  · exact D.extend_one f h.unit h.unit_spec.symm

end Binary

end

end Surfaces.Eff
