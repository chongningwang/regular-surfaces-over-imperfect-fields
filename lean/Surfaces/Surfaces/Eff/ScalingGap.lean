/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberLiftTest

/-! # The Čech generator under the two scaling charts -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.Binary

universe u
open SpecPoint LineFrame Polynomial
open scoped CategoryTheory.MonObj

attribute [local instance] SpecPoint.algebra

variable {k : Type u} [Field k] {D : Binary k} {H T : Over (Spec (.of k))} [GrpObj H]
  {K : InvertibleSheaf D.obj.left} {d : PointAction H D.obj} {s : T ⟶ H}
  {x : T ⟶ SpecOver k (D.Chart 0)} {a b : Γ(T.left, ⊤)ˣ} {n : ℕ}

open Scheme.Modules OpenSections
open scoped MonoidalCategory TensorProduct

/-- The overlap class represented by the last power of y divided by x. -/
def gapClass (D : Binary k) : Cohomology (𝟙_ D.curve.Modules) 1 :=
  boundary (D.j 0 ≫ D.ι 0) D.overlap_range D.two_charts D.overlap_range_over D.generator

theorem gapClass_ne (D : Binary k) : D.gapClass ≠ 0 := by
  let j := D.j 0 ≫ D.ι 0
  intro e
  rw [gapClass, criterion] at e
  obtain ⟨a, b, eq⟩ := e
  rw [map_sub, value_res (D.ι 0) rfl j D.overlap_range (D.inc 0).toRingHom rfl,
    value_res (D.ι 1) rfl j D.overlap_range (D.inc 1).toRingHom D.glue.w.symm] at eq
  exact D.nonzero_class _ _ eq.symm

private theorem span_one {M : Type u} [AddCommGroup M] [Module k M]
    (hd : Module.finrank k M = 1) {m : M} (hm : m ≠ 0) : Submodule.span k {m} = ⊤ := by
  have := Module.finite_of_finrank_pos (R := k) (M := M) (by rw [hd]; exact one_pos)
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_singleton hm, hd]

theorem gapClass_span (D : Binary k) :
    Submodule.span k {D.gapClass} = ⊤ := span_one D.h1 D.gapClass_ne

namespace Scaling

variable (w : D.Scaling n) {R : Type u} [CommRing R]

/-- Multiplier of the Čech representative under coordinate pullback. -/
def gap (s : Rˣ) : Rˣ := (w.α 0 s)⁻¹ * w.β 0 s ^ (D.r - 1)

omit [Field k] in
theorem gap_inv (s : Rˣ) (h : s ^ n = 1) :
    (w.gap s)⁻¹ = w.α 0 s * w.β 0 s := by
  have e : w.β 0 s ^ (D.r - 1) * w.β 0 s = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel D.pos]
    exact (w.powers h).2
  rw [gap, mul_inv, inv_inv, inv_eq_of_mul_eq_one_right e]

/-- A single substitution on the intersection induces the chart maps on
both sides and computes the cohomological multiplier over any coefficient algebra. -/
theorem gap_transition [Algebra k R] (s : Rˣ) (h : s ^ n = 1) (f : D.Overlap →ₐ[k] R) :
    ∃ g : D.Overlap →ₐ[k] R, (∀ i, g.comp (D.inc i) = w.move i s h (f.comp (D.inc i))) ∧
      g D.generator = (w.gap s).val * f D.generator := by
  obtain ⟨g, hg, hi⟩ := w.transition s h f
  have eu : Units.map g.toMonoidHom D.u = w.α 0 s * Units.map f.toMonoidHom D.u := by
    apply Units.ext
    have e := DFunLike.congr_fun hg (D.x 0)
    rw [AlgHom.comp_apply, move_x, AlgHom.comp_apply, inc_x_zero] at e
    exact e
  have ev : g D.v = (w.β 0 s).val * f D.v := by
    simpa only [AlgHom.comp_apply, move_y, inc_y_zero] using DFunLike.congr_fun hg (D.y 0)
  have ei : g (D.u⁻¹).val = ((w.α 0 s)⁻¹).val * f (D.u⁻¹).val := by
    change (Units.map g.toMonoidHom D.u⁻¹).val = _ * (Units.map f.toMonoidHom D.u⁻¹).val
    rw [map_inv, eu, mul_inv, map_inv, Units.val_mul]
  refine ⟨g, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hg
    · exact hi
  · change g ((D.u⁻¹).val * D.v ^ (D.r - 1)) =
      (w.gap s).val * f ((D.u⁻¹).val * D.v ^ (D.r - 1))
    rw [map_mul, map_pow, ei, ev, mul_pow, gap, Units.val_mul, Units.val_pow_eq_pow_val,
      map_mul, map_pow]
    ring

end Scaling

end Surfaces.Eff.Binary
