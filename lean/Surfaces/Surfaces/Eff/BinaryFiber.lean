/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryExtension

/-! # Singular points after extending the ground field
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace Binary

variable {k L : Type u} [Field k] [Field L] [Algebra k L] (D : Binary k)
  (f : D.Chart 0 →ₐ[k] L)

@[expose] def overPoint : (D.base L).Chart 0 →ₐ[L] L :=
  (D.base L).point 0 (f (D.x 0)) (f (D.y 0))
    (by rw [D.base_eval]; exact D.relation 0 f)

theorem overPoint_comp :
    ((D.overPoint f).restrictScalars k).comp (D.toBase 0 L) = f := by
  apply D.point_ext 0 <;>
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, toBase, point_x, point_y, overPoint]

theorem overPoint_chart :
    specMap ((D.overPoint f).restrictScalars k) ≫ D.extChart 0 L =
      lift (𝟙 _) (D.atChart 0 f) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, extChart_fst, specMap_comp, lift_fst, ← specMap_id]
    exact congrArg specMap (AlgHom.ext (fun x ↦ (D.overPoint f).commutes x))
  · rw [Category.assoc, extChart_snd, comp_atChart, overPoint_comp, lift_snd]

/-- The point (id, f) in the scalar extension has a nonregular local ring. -/
theorem fiber_singular (u : Critical D.e (f (D.x 0))) (v : Critical D.r (f (D.y 0)))
    (p : Spec (.of L)) :
    ¬ IsRegularLocalRing ((SpecOver k L ⊗ D.obj).left.presheaf.stalk
      ((lift (𝟙 _) (D.atChart 0 f)).left p)) := by
  rw [← overPoint_chart, Over.comp_left]
  intro h
  refine (D.base L).singular (D.overPoint f) p ?_ ?_
    ((isRegularLocalRing_stalk_iff_of_isOpenImmersion (D.extChart 0 L).left
      ((specMap ((D.overPoint f).restrictScalars k)).left p)).mp h)
  · rw [overPoint, point_x]
    exact u
  · rw [overPoint, point_y]
    exact v

theorem nonsmooth (u : Critical D.e (f (D.x 0))) (v : Critical D.r (f (D.y 0))) :
    ¬ Smooth (D.curve ↘ Spec (.of k)) := by
  intro h
  have : Smooth D.obj.hom := h
  have : Smooth (fst (SpecOver k L) D.obj).left := by rw [Over.fst_left]; infer_instance
  have : TauCeti.AlgebraicGeometry.IsRegular (SpecOver k L).left :=
    isRegular_Spec (.of L)
  have := TauCeti.AlgebraicGeometry.IsRegular.of_smooth (fst (SpecOver k L) D.obj).left
  exact D.fiber_singular f u v (IsLocalRing.closedPoint L) inferInstance

end Binary

end

end Surfaces.Eff
