/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.ExceptionalCurves.FirstKind
public import TauCeti.AlgebraicGeometry.LineBundle.HighDegree

/-! # A supporting divisor for a curve of the first kind -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass Module

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {i : CodimensionOnePoint X}
  (first : (prime i).IsExceptionalCurveOfFirstKind)

include h first

/-- Compute the cohomology of every nonnegative twist on the exceptional
curve over the original field. Degree zero gives an actual trivialization. -/
theorem exceptional_restriction (P : InvertibleSheaf (prime i).subscheme) (n : ℕ)
    (degree : let _ := curveOver k i; P.eulerDegree k = n * weight k i) :
    let _ := curveOver k i
    Subsingleton (Cohomology P.obj 1) ∧
    (finrank k (Cohomology P.obj 0) : ℤ) = (n + 1 : ℤ) * weight k i ∧
    (n = 0 → LineBundleClass.mk P = 1) := by
  let _ := curveOver k i
  dsimp only at degree ⊢
  let C := (prime i).subscheme
  have : C.IsCurveOver k := h.prime_curve i
  have genus : Scheme.genus k C = 0 :=
    (Scheme.genus_def k _).trans (first.finrank_cohomology_one_trivial_eq_zero k)
  have pos := h.weight_positive i
  let L := pullback (prime i).subschemeι (LineBundleClass.mk (h.cartier i).toInvertibleSheaf)⁻¹
  have self : eulerDegree k L = -weight k i := by
    simpa only [entry, intersectionNumber_def] using exceptional_self h i first
  have : IsRegular C := Curve.regular_of_degree L genus (self.trans_lt (neg_neg_of_pos pos)) self
  have := Scheme.IsCurveOver.isNoetherian k C
  have (t : CodimensionOnePoint C) : IsDiscreteValuationRing (C.presheaf.stalk (t : C)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨K, field, over, curve, const⟩ := Curve.constant_base k C
  have g := first.finrank_cohomology_one_trivial_eq_zero K
  have d : P.eulerDegree K = n := by
    have eq := P.eulerDegree_mul_finrank_cohomology_zero_trivial k K
      (isField_of_universallyClosed k (C ↘ Spec (.of k)))
    rw [finrank_cohomology_zero_trivial_eq_one_of_surjective K const.2, Nat.cast_one,
      mul_one, degree, mul_comm (n : ℤ)] at eq
    exact mul_left_cancel₀ pos.ne' eq.symm
  have dim := Scheme.IsCurveOver.coheight_le_one (k := K) (X := C)
  have van := InvertibleSheaf.subsingleton_cohomology_one_of_two_mul_genus_sub_two_lt_eulerDegree
    dim Scheme.IsCurveOver.isFunctionField (exact_constants const) P (by rw [d, g]; omega)
  refine ⟨van, ?_, fun zero ↦ ?_⟩
  · have z : finrank k (Cohomology P.obj 1) = 0 := finrank_zero_of_subsingleton
    rw [InvertibleSheaf.eulerDegree_eq_finrank_sub, z,
      first.finrank_cohomology_one_trivial_eq_zero k] at degree
    rw [add_mul, one_mul]
    dsimp only [weight] at degree ⊢
    omega
  apply (eulerDegree_eq_zero_iff_of_genus_eq_zero dim const.2
    ((Scheme.genus_def K _).trans g) _).mp
  rw [eulerDegree_mk, d, zero, Nat.cast_zero]

/-- Adding the correct multiple of the curve makes the ample class trivial
on it while preserving strict positivity on every other prime. -/
theorem supporting_divisor :
    ∃ (H : SchemeWeilDivisor X) (d : ℕ), (h.line H).IsAmple ∧ 0 < d ∧
      let D := H + d • Finsupp.single i (1 : ℤ)
      row h i D = 0 ∧ pullback (prime i).subschemeι (h.line D) = 1 ∧
      ∀ j, j ≠ i → 0 < row h j D := by
  obtain ⟨a, amp⟩ := h.ample
  obtain ⟨H, rep⟩ := h.line_surjective a
  have positive (j) : 0 < row h j H := by
    let _ := curveOver k j
    have := h.prime_curve j
    rw [row, h.pairing_eq_degree, rep]
    exact Ample.positive _ k amp
  obtain ⟨r, eq⟩ := row_dvd h i H
  have pos : 0 < r := pos_of_mul_pos_right (eq ▸ positive i) (h.weight_positive i).le
  let d := r.toNat
  have cast : (d : ℤ) = r := Int.toNat_of_nonneg pos.le
  let D := H + d • Finsupp.single i (1 : ℤ)
  have formula (j) : row h j D = row h j H + r * h.entry j i := by
    rw [show D = _ from rfl, map_add, map_nsmul, nsmul_eq_mul, cast, row, pairing_single,
      one_mul, one_mul]
  have zero : row h i D = 0 := by
    rw [formula, eq, exceptional_self h i first]
    ring
  refine ⟨H, d, rep.symm ▸ amp, by omega, zero, ?_, ?_⟩
  · let _ := curveOver k i
    obtain ⟨P, hp⟩ := mk_surjective (pullback (prime i).subschemeι (h.line D))
    have deg : P.eulerDegree k = (0 : ℕ) * weight k i := by
      rw [row, h.pairing_eq_degree, intersectionNumber_def, ← hp, eulerDegree_mk] at zero
      simpa using zero
    exact hp.symm.trans ((h.exceptional_restriction first P 0 deg).2.2 rfl)
  · intro j ne
    change 0 < row h j D
    rw [formula]
    exact add_pos_of_pos_of_nonneg (positive j) (mul_nonneg pos.le (h.entry_facts ne).2)

end Surfaces.Red.RegularSurface
