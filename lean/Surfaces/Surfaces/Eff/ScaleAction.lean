/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ScaleGlue
public import Surfaces.Eff.CuspParametrization
public import Surfaces.Eff.BinaryFiber

/-! # The global scaling action and scheme-theoretically fixed points
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace Binary.Scaling

variable {k : Type u} [Field k] {D : Binary k} {n : ℕ} (w : Scaling D n)
  {T U : Over (Spec (.of k))}

/-- Scaling acts on the entire proper curve, including the chart at infinity. -/
@[expose] def action : PointAction (Mu.group k n) D.obj where
  act s x := lift s x ≫ w.family.choose
  natural a s x := by rw [← Category.assoc, comp_lift]
  one x := by
    apply local_ext D.incl D.covered x
    intro U p i y eq
    rw [← Category.assoc, comp_lift, MonObj.comp_one, eq, w.family.choose_spec,
      (w.chart i).one]
  mul s t x := by
    apply local_ext D.incl D.covered x
    intro U p i y eq
    simp only [← Category.assoc, comp_lift, MonObj.comp_mul, eq, w.family.choose_spec,
      (w.chart i).mul]

theorem on_chart (i : Fin 2) (s : T ⟶ Mu.group k n) (x : T ⟶ SpecOver k (D.Chart i)) :
    w.action.act s (x ≫ D.incl i) = (w.chart i).act s x ≫ D.incl i :=
  w.family.choose_spec _ s i x

variable {L : Type u} [Field L] [Algebra k L]

/-- The two partials vanish and every coordinate with positive weight vanishes. -/
@[expose] def Center (f : D.Chart 0 →ₐ[k] L) : Prop :=
  Critical D.e (f (D.x 0)) ∧ Critical D.r (f (D.y 0)) ∧
    (w.wx = 0 ∨ f (D.x 0) = 0) ∧ (w.wy = 0 ∨ f (D.y 0) = 0)

variable {w} {f : D.Chart 0 →ₐ[k] L}

open SpecPoint

attribute [local instance] SpecPoint.algebra

theorem Center.fixed (h : w.Center f) (s : T ⟶ Mu.group k n) (a : T ⟶ SpecOver k L) :
    w.action.act s (a ≫ D.atChart 0 f) = a ≫ D.atChart 0 f := by
  rw [atChart, ← Category.assoc, on_chart]
  apply congrArg (· ≫ D.incl 0)
  apply SpecPoint.ext
  rw [action_coords, post]
  apply D.point_ext
  · rcases h.2.2.1 with e | e <;> simp [α, e]
  · rcases h.2.2.2 with e | e <;> simp [β, e]

theorem Center.map (h : w.Center f) {F : Type u} [Field F] [Algebra k F] (g : L →ₐ[k] F) :
    w.Center (g.comp f) := by
  exact ⟨h.1.map g.toRingHom, h.2.1.map g.toRingHom,
    h.2.2.1.imp_right (fun e ↦ by rw [AlgHom.comp_apply, e, map_zero]),
    h.2.2.2.imp_right (fun e ↦ by rw [AlgHom.comp_apply, e, map_zero])⟩

end Binary.Scaling

end

end Surfaces.Eff
