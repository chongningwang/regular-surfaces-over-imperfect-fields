/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SectionSquare
public import Surfaces.Eff.SplitBoundary

/-! # Splitting the anticanonical boundary along a ruling

A negative horizontal component cannot be a section. If a bisection
moves, use the pole divisor of the ratio of two members as the nef
part. Only a fixed bisection of negative square is left over.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A : Model k} {r : NegativeRuling k A.X A.K}
  {D H : SchemeWeilDivisor A.X} {i : CodimensionOnePoint A.X}

structure FixedBisection (A : Model k) (r : NegativeRuling k A.X A.K)
    (D : SchemeWeilDivisor A.X) (i : CodimensionOnePoint A.X) : Prop where
  effective : ∀ j, 0 ≤ D j
  total : fiberDegree r.g D = 2
  canonical : NumTrivial k A.X (A.regular.line (A.K + D))
  coeff : D i = 1
  two : horizontalDegree (onPrime r.g i) = 2
  negative : A.regular.entry i i < 0
  fixed : ∀ P : SchemeWeilDivisor A.X, A.regular.line P = 1 → P⁻ ≤ D → 0 ≤ P i

theorem split_of_nef (num : NumTrivial k A.X (A.regular.line (A.K + D)))
    (pos : ∀ j, 0 ≤ H j) (nef : ∀ j, 0 ≤ row A.regular j H) (le : H ≤ D)
    (degree : fiberDegree r.g H = fiberDegree r.g D) :
    SplitBoundary A r H (D - H) := by
  refine ⟨pos, nef, Finsupp.le_def.mp (sub_nonneg.mpr le), by rw [map_sub, degree, sub_self], ?_⟩
  apply DFunLike.ext
  intro T
  have z := numTrivial_pair A.regular num T
  rw [map_add, LinearMap.add_apply] at z
  rw [map_neg, LinearMap.neg_apply, LinearMap.add_apply, map_sub, LinearMap.sub_apply]
  omega

theorem split_alternative (eff : ∀ j, 0 ≤ D j) (total : fiberDegree r.g D = 2)
    (num : NumTrivial k A.X (A.regular.line (A.K + D)))
    (section_sq : ∀ j, 0 < D j → horizontalDegree (onPrime r.g j) = 1 → 0 ≤ A.regular.entry j j) :
    (∃ H V, H + V = D ∧ SplitBoundary A r H V) ∨ ∃ i, FixedBisection A r D i := by
  classical
  by_cases all : ∀ j, 0 < D j → 0 < horizontalDegree (onPrime r.g j) → 0 ≤ A.regular.entry j j
  · let hor (j) := 0 < horizontalDegree (onPrime r.g j)
    let H := D.filter hor
    have pos (j) : 0 ≤ H j := by
      simp only [H, Finsupp.filter_apply]
      split
      · exact eff j
      exact le_rfl
    have le : H ≤ D := by
      apply Finsupp.le_def.mpr
      intro j
      simp only [H, Finsupp.filter_apply]
      split
      · exact le_rfl
      exact eff j
    have nef (j) : 0 ≤ row A.regular j H := by
      by_cases z : H j = 0
      · exact away_nonneg A.regular pos z
      have gt := (pos j).lt_of_ne (Ne.symm z)
      rw [show H = _ from rfl, Finsupp.filter_apply] at gt
      split at gt
      · exact le_trans (mul_nonneg (pos j) (all j gt ‹hor j›)) (row_lower A.regular pos j)
      exact (lt_irrefl _ gt).elim
    have degree : fiberDegree r.g H = fiberDegree r.g D := by
      have z : fiberDegree r.g (D - H) = 0 := by
        rw [fiberDegree_sum]
        apply Finset.sum_eq_zero
        intro j hj
        have v : ¬ hor j := fun e ↦ Finsupp.mem_support_iff.mp hj
          (by simp [H, Finsupp.filter_apply_pos _ _ e])
        have eq : horizontalDegree (onPrime r.g j) = 0 := Nat.eq_zero_of_not_pos v
        simp [eq]
      rw [map_sub, sub_eq_zero] at z
      exact z.symm
    exact .inl ⟨_, _, add_sub_cancel .., split_of_nef num pos nef le degree⟩
  push Not at all
  obtain ⟨j, gt, pos, neg⟩ := all
  have bound := (fiberDegree_bound r.g eff j).trans total.le
  have le := le_mul_of_one_le_left (Int.natCast_nonneg (horizontalDegree (onPrime r.g j)))
    (show 1 ≤ D j by omega)
  have two : horizontalDegree (onPrime r.g j) = 2 := by
    have ne : horizontalDegree (onPrime r.g j) ≠ 1 := fun one ↦ neg.not_ge (section_sq j gt one)
    omega
  rw [two, Nat.cast_ofNat] at bound
  have one : D j = 1 := by omega
  by_cases fix : ∀ P : SchemeWeilDivisor A.X, A.regular.line P = 1 → P⁻ ≤ D → 0 ≤ P j
  · exact .inr ⟨j, eff, total, num, one, two, neg, fix⟩
  push Not at fix
  obtain ⟨P, t, small, low⟩ := fix
  have pos' := Finsupp.le_def.mp (negPart_nonneg P)
  have deg := fiberDegree_bound r.g pos' j
  rw [two, Nat.cast_ofNat] at deg
  have high : 0 < P⁻ j := by
    rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply]
    exact lt_sup_of_lt_left (neg_pos.mpr low)
  have up := fiberDegree_mono r.g small
  exact .inl ⟨P⁻, D - P⁻, add_sub_cancel ..,
    split_of_nef num pos' (principal_negative_nef A.regular t) small (by omega)⟩

end Surfaces.Eff
