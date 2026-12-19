/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MovingResolution

/-! # A moving vertical divisor contains a whole fiber

A principal divisor with vertical poles has vertical zeros as well.
Over each closed point it is an integral multiple of the complete
scheme-theoretic fiber, even when that fiber is reducible.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X B : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K D P F : SchemeWeilDivisor X} {d : ℤ}
  {n : ℕ} {g : X ⟶ B} {i : CodimensionOnePoint X}

section

variable [IsIntegral B]

theorem fiberDegree_mono (g : X ⟶ B) (le : D ≤ F) : fiberDegree g D ≤ fiberDegree g F := by
  have a := fiberDegree_nonneg g (Finsupp.le_def.mp (sub_nonneg.mpr le))
  rwa [map_sub, sub_nonneg] at a

theorem vertical_small (g : X ⟶ B) (eff : ∀ i, 0 ≤ F i)
    (le : n • F ≤ D) (lt : fiberDegree g D < (n : ℤ)) : fiberDegree g F = 0 := by
  have upper := (fiberDegree_mono g le).trans_lt lt
  rw [map_nsmul, nsmul_eq_mul] at upper
  have low := fiberDegree_nonneg g eff
  by_contra ne
  exact upper.not_ge (le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega))

theorem fiberDegree_bound (g : X ⟶ B) (eff : ∀ i, 0 ≤ D i) (i) :
    D i * horizontalDegree (onPrime g i) ≤ fiberDegree g D := by
  rw [fiberDegree_sum]
  by_cases mem : i ∈ D.support
  · exact Finset.single_le_sum (f := fun j ↦ D j * horizontalDegree (onPrime g j))
      (fun j _ ↦ mul_nonneg (eff j) (Int.natCast_nonneg _)) mem
  rw [Finsupp.notMem_support_iff.mp mem, zero_mul]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (eff j) (Int.natCast_nonneg _)

theorem coeff_zero_of_vertical (eff : ∀ i, 0 ≤ D i) (vert : fiberDegree g D = 0)
    (pos : 0 < horizontalDegree (onPrime g i)) : D i = 0 := by
  have le := (fiberDegree_bound g eff i).trans vert.le
  exact le_antisymm (le_of_not_gt fun lt ↦
    (mul_pos lt (Int.natCast_pos.mpr pos)).not_ge le) (eff i)

/-- Numerical and effectivity properties of the whole fiber used below. -/
structure FullFiber (h : RegularSurface k X) (g : X ⟶ B)
    (F : SchemeWeilDivisor X) (d : ℤ) : Prop where
  positive : 0 < d
  effective : ∀ i, 0 ≤ F i
  vertical : fiberDegree g F = 0
  projection : ∀ D, h.pairing D F = fiberDegree g D * d

namespace FullFiber

variable (f : FullFiber h g F d)

include f

theorem row_formula (i) : row h i F = horizontalDegree (onPrime g i) * d := by
  change h.pairing (primeDiv i) _ = _
  rw [f.projection, fiberDegree_prime]

theorem nef (i) : 0 ≤ row h i F := by
  rw [f.row_formula]
  exact mul_nonneg (Int.natCast_nonneg _) f.positive.le

theorem meet (pos : 0 < horizontalDegree (onPrime g i)) : weight k i ≤ row h i F := by
  apply Int.le_of_dvd _ (row_dvd h i F)
  rw [f.row_formula]
  exact mul_pos (Int.natCast_pos.mpr pos) f.positive

end FullFiber

end

variable [B.Over (Spec (.of k))] [B.IsCurveOver k]

theorem vertical_principal (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))
    (amp : ∃ a : LineBundleClass B, a.IsAmple) (t : h.line P = 1)
    (vert : fiberDegree g P⁻ = 0) (hi : i ∈ P.support) : IsClosed {g (i : X)} := by
  have zero := fiberDegree_zero h base amp
    (show NumTrivial k X (h.line P) by rw [t]; exact numTrivial_one)
  have z : fiberDegree g P⁺ = 0 := by
    rw [← posPart_sub_negPart P, map_sub, vert, sub_zero] at zero
    exact zero
  by_cases hi' : i ∈ P⁻.support
  · exact closed_of_fiberDegree_zero h base amp (Finsupp.le_def.mp (negPart_nonneg P)) vert hi'
  apply closed_of_fiberDegree_zero h base amp (Finsupp.le_def.mp (posPart_nonneg P)) z
  rw [Finsupp.mem_support_iff]
  intro eq
  apply Finsupp.mem_support_iff.mp hi
  rw [← posPart_sub_negPart P, Finsupp.sub_apply, eq,
    Finsupp.notMem_support_iff.mp hi', sub_zero]

theorem whole_fiber (r : NegativeRuling k X K) (th : h.SerreTheory K)
    (t : h.line P = 1) (neg : P i < 0) (vert : fiberDegree r.g P⁻ = 0) :
    ∃ F : SchemeWeilDivisor X,
      FullFiber h r.g F ((r.B ↘ Spec (.of k)).residueDegree (r.g i)) ∧ F ≤ P⁻ ∧
        IsClosed {r.g (i : X)} := by
  classical
  let b := r.g i
  let D := P.filter (fun j : CodimensionOnePoint X ↦ r.g j = b)
  have closed := fun j hj ↦ vertical_principal r.base r.ample t vert (i := j) hj
  have cl : IsClosed {b} := closed i (Finsupp.mem_support_iff.mpr neg.ne)
  have flat (j) : row h j P = 0 := (numTrivial_rows h).mp
    (show NumTrivial k X (h.line P) by rw [t]; exact numTrivial_one) j
  obtain ⟨F, M, m, rep, deg, pos, supp, eq⟩ := vertical_multiple h r.base th (r.degree th)
    r.connected cl (D := D) (fun j hj ↦ by
      rw [show D = P.filter _ from rfl, Finsupp.support_filter, Finset.mem_filter] at hj
      exact hj.2)
    (fun _ hj ↦ flat_part h cl closed (fun j _ ↦ flat j) hj)
  have low : m < 0 := by
    have e := DFunLike.congr_fun eq i
    rw [Finsupp.smul_apply, smul_eq_mul] at e
    have di : D i = P i := Finsupp.filter_apply_pos _ _ (show r.g i = b from rfl)
    rw [← di, e] at neg
    exact lt_of_not_ge fun le ↦ neg.not_ge (mul_nonneg le (pos i))
  have nz := (r.B ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed cl
  refine ⟨F, ⟨Int.natCast_pos.mpr (Nat.pos_of_ne_zero nz), pos, ?_, ?_⟩,
    Finsupp.le_def.mpr fun j ↦ ?_, cl⟩
  · exact fiberDegree_vertical r.g fun j hj ↦
      vertical_prime (k := k) (((supp j).mp hj).symm ▸ cl)
  · intro A
    rw [fiber_pairing h r.base rep, deg]
    rfl
  by_cases hj : j ∈ F.support
  · have e := DFunLike.congr_fun eq j
    have dj : D j = P j := Finsupp.filter_apply_pos _ _ ((supp j).mp hj)
    rw [dj, Finsupp.smul_apply, smul_eq_mul] at e
    rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, e, ← neg_mul]
    exact le_sup_of_le_left (le_mul_of_one_le_left (pos j) (by omega))
  rw [Finsupp.notMem_support_iff.mp hj]
  exact Finsupp.le_def.mp (negPart_nonneg P) j

end Surfaces.Eff
