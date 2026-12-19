/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ActionProduct
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_

/-! # The diagonal action of the scheme-theoretic kernel

For each test scheme the difference of two parameters with the same
image in X factors uniquely through the kernel. The corresponding
action on the origin fiber is the inverse of the restricted action.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {S : Scheme.{u}} {A E X H T : Over S} [GrpObj A] [GrpObj E] [IsCommMonObj E]
  [GrpObj H] {a : X ⟶ A} {v : E ⟶ A} [IsMonHom v]
  {i : H ⟶ E} [IsMonHom i]

namespace Translation

open OriginFiber

variable (d : Translation a v) (ker : IsPullback i (toUnit _) v η[A])

include ker in
omit [GrpObj E] [IsCommMonObj E] [GrpObj H] [IsMonHom v] [IsMonHom i] in
theorem kernel_point (s : T ⟶ H) : (s ≫ i) ≫ v = 1 := by
  rw [Category.assoc, ker.w, ← Hom.one_def, MonObj.comp_one]

include ker in
omit [GrpObj H] [IsMonHom i] in
theorem kernel_fiber (s : T ⟶ H) (z : T ⟶ OriginFiber a) :
    d.act (s ≫ i)⁻¹ (z ≫ incl a) ≫ a = 1 := by
  rw [d.image, GrpObj.inv_comp, kernel_point ker, Category.assoc,
    OriginFiber.image, MonObj.comp_one, inv_one, mul_one]

/-- The kernel acts on the origin fiber by inverse translation. -/
noncomputable def fiberAction : PointAction H (OriginFiber a) where
  act s z := point _ (d.kernel_fiber ker s z)
  natural f s z := by
    apply OriginFiber.ext
    rw [Category.assoc, point_incl, point_incl, d.natural, GrpObj.comp_inv,
      Category.assoc, Category.assoc]
  one z := by
    apply OriginFiber.ext
    rw [point_incl, MonObj.one_comp, inv_one, d.one]
  mul g h z := by
    apply OriginFiber.ext
    rw [point_incl, point_incl, point_incl, MonObj.mul_comp, mul_inv, d.mul]

/-- Translation on the first factor, inverse translation on the second. -/
noncomputable def diagonal : PointAction H (E ⊗ OriginFiber a) where
  act s y := lift ((s ≫ i) * (y ≫ fst _ _)) ((d.fiberAction ker).act s (y ≫ snd _ _))
  natural f s y := by
    rw [comp_lift, MonObj.comp_mul, (d.fiberAction ker).natural]
    simp only [Category.assoc]
  one y := by
    rw [MonObj.one_comp, one_mul, (d.fiberAction ker).one, lift_comp_fst_snd]
  mul g h y := by
    rw [lift_fst, lift_snd, MonObj.mul_comp, mul_assoc, (d.fiberAction ker).mul]

theorem invariant (s : T ⟶ H) (y : T ⟶ E ⊗ OriginFiber a) :
    (d.diagonal ker).act s y ≫ d.quotient = y ≫ d.quotient := by
  change lift ((s ≫ i) * (y ≫ fst _ _)) ((d.fiberAction ker).act s (y ≫ snd _ _)) ≫ _ = _
  rw [d.pair_quotient, d.comp_quotient]
  change d.act _ (point _ _ ≫ incl a) = _
  rw [point_incl, ← d.mul, mul_comm (s ≫ i), mul_inv_cancel_right, Category.assoc]

include ker in
theorem relation (x y : T ⟶ E ⊗ OriginFiber a) (e : x ≫ d.quotient = y ≫ d.quotient) :
    ∃! s : T ⟶ H, (d.diagonal ker).act s x = y := by
  let t := x ≫ fst _ _
  let u := y ≫ fst _ _
  have h : t ≫ v = u ≫ v := by
    simpa only [t, u, Category.assoc, d.square] using congrArg (· ≫ a) e
  have hv : (u * t⁻¹) ≫ v = toUnit T ≫ η[A] := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, h, mul_inv_cancel, ← Hom.one_def]
  refine ⟨ker.lift _ _ hv, ?_, ?_⟩
  · apply d.product.hom_ext
    · exact (d.invariant ker _ _).trans e
    · change lift _ _ ≫ fst _ _ = _
      rw [lift_fst, ker.lift_fst]
      exact inv_mul_cancel_right u t
  · intro s eq
    apply ker.hom_ext _ (toUnit_unique _ _)
    rw [ker.lift_fst, ← eq_mul_inv_iff_mul_eq.mpr (show (s ≫ i) * t = u from by
      simpa only [diagonal, lift_fst] using congrArg (· ≫ fst _ _) eq)]

theorem orbit_iff (x y : T ⟶ E ⊗ OriginFiber a) :
    x ≫ d.quotient = y ≫ d.quotient ↔ ∃ s : T ⟶ H, (d.diagonal ker).act s x = y := by
  refine ⟨fun e ↦ (d.relation ker x y e).exists, ?_⟩
  rintro ⟨s, rfl⟩
  exact (d.invariant ker s x).symm

theorem diagonal_pair (s : T ⟶ H) (t : T ⟶ E) (z : T ⟶ OriginFiber a) :
    (d.diagonal ker).act s (lift t z) =
      lift ((s ≫ i) * t) ((d.fiberAction ker).act s z) := by
  simp only [diagonal, lift_fst, lift_snd]

end Translation

end Surfaces.Eff
