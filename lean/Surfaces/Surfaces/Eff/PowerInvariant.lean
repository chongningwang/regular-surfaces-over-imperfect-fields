/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PowerProjection

/-! # The power projection is invariant on all scheme-valued points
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

open SpecPoint Polynomial TauCeti.AlgebraicGeometry.projectiveLine

attribute [local instance] SpecPoint.algebra

theorem chart_invariant (i : Fin 2) (s : T ⟶ Mu.group k n) (x : T ⟶ SpecOver k (D.Chart i)) :
    (w.chart i).act s x ≫ D.powMap n i = x ≫ D.powMap n i := by
  have hn : w.α i (Mu.value s) ^ n = 1 := by
    have e : (Mu.value s ^ w.wx) ^ n = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, Mu.pow, one_pow]
    by_cases h : i = 0
    · simp only [α, h, ite_true, e]
    · simp only [α, h, ite_false, inv_pow, e, inv_one]
  apply SpecPoint.ext
  rw [powMap, post, post, action_coords]
  apply Polynomial.algHom_ext
  rw [AlgHom.comp_apply, aeval_X, map_pow, move_x, mul_pow, ← Units.val_pow_eq_pow_val, hn,
    Units.val_one, one_mul, AlgHom.comp_apply, aeval_X, map_pow]

/-- The common finite map to the projective line used in descent. -/
@[expose] def invariantMap (D : Binary k) (n : ℕ) :
    D.obj ⟶ (projectiveLine k).asOver (Spec (.of k)) :=
  (D.powerProjection n).asOver _

instance finite [NeZero n] : IsFinite (invariantMap D n).left := D.pow_finite n

theorem invariant (s : T ⟶ Mu.group k n) (z : T ⟶ D.obj) :
    w.action.act s z ≫ invariantMap D n = z ≫ invariantMap D n := by
  apply local_ext D.incl D.covered z
  intro U p i x eq
  rw [← Category.assoc, ← Category.assoc, w.action.natural, eq, on_chart]
  apply Over.OverMorphism.ext
  let y := (w.chart i).act (p ≫ s) x
  change (y.left ≫ D.ι i) ≫ D.powerProjection n = (x.left ≫ D.ι i) ≫ D.powerProjection n
  have e : y.left ≫ (D.powMap n i).left = x.left ≫ (D.powMap n i).left :=
    congrArg Over.Hom.left (w.chart_invariant i (p ≫ s) x)
  erw [Category.assoc, Category.assoc, D.power_project, ← Category.assoc, ← Category.assoc, e]
  erw [Category.assoc, Category.assoc, D.power_project]

end Binary.Scaling

end

end Surfaces.Eff
