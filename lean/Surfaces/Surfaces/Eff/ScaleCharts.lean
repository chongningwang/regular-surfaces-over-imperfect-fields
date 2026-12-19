/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ScaleOverlap
public import Surfaces.Eff.SpecPoint
public import Surfaces.Eff.BinaryExtension
public import Surfaces.Eff.Mu

/-! # The group scheme of roots of unity acts on the affine charts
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

open SpecPoint

attribute [local instance] SpecPoint.algebra

/-- A point in either chart moves by the indicated coordinate weights. -/
@[expose] def chart (i : Fin 2) : PointAction (Mu.group k n) (SpecOver k (D.Chart i)) where
  act s x := ofCoords (w.move i (Mu.value s) (Mu.pow s) (coords x))
  natural a s x := by
    apply SpecPoint.ext
    rw [pre, coords_ofCoords, coords_ofCoords, pre, w.move_comp]
    congr 1
  one x := by
    apply SpecPoint.ext
    rw [coords_ofCoords]
    simpa only [Mu.one] using w.move_one i (coords x)
  mul s t x := by
    apply SpecPoint.ext
    rw [coords_ofCoords, coords_ofCoords, coords_ofCoords]
    simpa only [Mu.mul] using w.move_mul i _ _ (Mu.pow s) (Mu.pow t) (coords x)

theorem action_coords (i : Fin 2) (s : T ⟶ Mu.group k n) (x : T ⟶ SpecOver k (D.Chart i)) :
    coords ((w.chart i).act s x) = w.move i (Mu.value s) (Mu.pow s) (coords x) :=
  coords_ofCoords _

theorem along_intersection (s : T ⟶ Mu.group k n) (x : T ⟶ SpecOver k D.Overlap) :
    (w.chart 0).act s (x ≫ specMap (D.inc 0)) ≫ D.incl 0 =
    (w.chart 1).act s (x ≫ specMap (D.inc 1)) ≫ D.incl 1 := by
  obtain ⟨g, h, j⟩ := w.transition _ (Mu.pow s) (coords x)
  have eq (i : Fin 2) (hi : g.comp (D.inc i) = w.move i _ (Mu.pow s) ((coords x).comp (D.inc i))) :
      (w.chart i).act s (x ≫ specMap (D.inc i)) = ofCoords g ≫ specMap (D.inc i) := by
    apply SpecPoint.ext
    rw [action_coords, post, post, coords_ofCoords, hi]
  have gl : specMap (D.inc 0) ≫ D.incl 0 = specMap (D.inc 1) ≫ D.incl 1 :=
    Over.OverMorphism.ext D.glue.w
  rw [eq 0 h, eq 1 j, Category.assoc, Category.assoc, gl]

end Binary.Scaling

end

end Surfaces.Eff
