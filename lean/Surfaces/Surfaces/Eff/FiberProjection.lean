/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberDegree

/-! # Projection to the base of a ruling

Intersect with the pullback of a positive-degree class on the base.
Numerical triviality measured on closed curves implies degree zero on
the generic fiber, including for inseparable horizontal curves.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {B T X : Scheme.{u}}
    [B.Over (Spec (.of k))] [B.IsCurveOver k]

theorem curve_generic_not_closed (k : Type u) [Field k] {B : Scheme.{u}}
    [B.Over (Spec (.of k))] [B.IsCurveOver k] : ¬ IsClosed {genericPoint B} := by
  intro closed
  have all (x : B) : x = genericPoint B := (genericPoint_specializes x).mem_closed closed rfl
  have sub : Subsingleton B := ⟨fun x y ↦ (all x).trans (all y).symm⟩
  have zero := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr sub
  rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one k] at zero
  contradiction

variable [T.Over (Spec (.of k))] [T.IsCurveOver k]

theorem over_curve_proper (σ : T ⟶ B) (e : σ ≫ B ↘ Spec (.of k) = T ↘ Spec (.of k)) :
    IsProper σ := by
  have : IsProper (σ ≫ B ↘ Spec (.of k)) := by rw [e]; infer_instance
  exact IsProper.of_comp σ (B ↘ Spec (.of k))

theorem over_curve_finite (σ : T ⟶ B) [IsDominant σ]
    (e : σ ≫ B ↘ Spec (.of k) = T ↘ Spec (.of k)) : IsFinite σ := by
  have := over_curve_proper σ e
  apply Curve.finite_of_not_closed k σ
  rw [σ.genericPoint_eq_of_isDominant]
  exact curve_generic_not_closed k

theorem curve_degree_formula (σ : T ⟶ B) (e : σ ≫ B ↘ Spec (.of k) = T ↘ Spec (.of k))
    (M : LineBundleClass B) :
    eulerDegree k (pullback σ M) = horizontalDegree σ * eulerDegree k M := by
  have := over_curve_proper σ e
  by_cases dom : IsDominant σ
  · have : σ.IsOver (Spec (.of k)) := ⟨e⟩
    have := over_curve_finite σ e
    rw [horizontal_eq, Curve.degree k]
  have h : IsClosed {σ (genericPoint T)} :=
    Scheme.isClosed_singleton_of_ne_genericPoint
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
      (mt isDominant_iff_genericPoint_eq.mpr dom)
  have z : horizontalDegree σ = 0 := by simp [horizontalDegree, dom]
  rw [z, Nat.cast_zero, zero_mul, ← intersectionNumber_def]
  apply intersectionNumber_eq_zero_of_eq_comp k σ σ.toImage σ.imageι
    σ.toImage_imageι.symm (t := σ.toImage (genericPoint T))
  intro y
  obtain ⟨x, rfl⟩ := σ.toImage_surjective_of_isClosed_range σ.isClosedMap.isClosed_range y
  have eq : σ x = σ (genericPoint T) :=
    ((genericPoint_specializes x).map σ.continuous).mem_closed h rfl
  apply specializes_of_eq
  apply σ.imageι.isClosedEmbedding.injective
  simpa only [← Scheme.Hom.comp_apply, σ.toImage_imageι] using eq

variable [X.Over (Spec (.of k))] (h : RegularSurface k X)
    {g : X ⟶ B} (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))

include base

theorem fiber_pairing {H : SchemeWeilDivisor X} {L : LineBundleClass B}
    (eq : h.line H = pullback g L) (D : SchemeWeilDivisor X) :
    h.pairing D H = fiberDegree g D * eulerDegree k L := by
  rw [expand_left, fiberDegree_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let _ := curveOver k i
  have := h.prime_curve i
  rw [row, h.pairing_eq_degree, eq, intersectionNumber_pullback, intersectionNumber_def,
    mul_assoc, curve_degree_formula (onPrime g i) (by rw [onPrime, Category.assoc, base]; rfl)]

include h in
theorem fiberDegree_zero (amp : ∃ L : LineBundleClass B, L.IsAmple)
    {D : SchemeWeilDivisor X} (n : NumTrivial k X (h.line D)) : fiberDegree g D = 0 := by
  obtain ⟨L, hl⟩ := amp
  obtain ⟨H, eq⟩ := h.line_surjective (pullback g L)
  have p := Ample.positive (𝟙 B) k hl
  rw [intersectionNumber_def, pullback_id] at p
  exact (mul_eq_zero.mp ((fiber_pairing h base eq D).symm.trans
    (numTrivial_pair h n H))).resolve_right p.ne'

end Surfaces.Eff
