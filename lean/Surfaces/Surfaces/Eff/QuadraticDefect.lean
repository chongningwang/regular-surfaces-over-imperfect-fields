/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DoubleCoordinate

/-! # A quadratic extension of constants on a curve

If its Euler characteristic is positive above a base of positive
genus, the trace cannot separate the extra constant. The coordinate
of its square root must then have poles of large total degree.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Module Scheme.Modules

variable {k : Type u} [Field k] [CharP k 2] {T B : Scheme.{u}} [T.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] [T.IsCurveOver k] [B.IsCurveOver k] [IsNoetherian T] [IsNoetherian B]
  [IsNormalScheme T] [IsNormalScheme B] {f : T ⟶ B} [IsDominant f]
  (base : f ≫ B ↘ Spec (.of k) = T ↘ Spec (.of k)) (two : horizontalDegree f = 2)
  (const : Function.Bijective (baseRingToGlobalSections k B))
  (gen : 0 < Scheme.genus k B) (large : 2 ≤ curveEuler k T) (j : CodimensionOnePoint B)

include base two const gen large j

theorem quadratic_constant :
    ∃ (a : k) (x : T.functionField) (l : SecondCoordinate k f),
      (∀ c : k, a ≠ c ^ 2) ∧ x ^ 2 = algebraMap k T.functionField a ∧
      ∀ z, ∃ u : B.functionField,
        z = f.functionFieldMap.hom u + f.functionFieldMap.hom (l.q z) * x := by
  have := charP_of_injective_ringHom (algebraMap k B.functionField).injective 2
  have := charP_of_injective_ringHom (algebraMap k T.functionField).injective 2
  have := over_curve_finite f base
  have : f.IsOver (Spec (.of k)) := ⟨base⟩
  obtain ⟨x, reg, nc⟩ := extra_constant large
  obtain ⟨l, rep⟩ := quadratic_coordinate base two const reg nc
  let _ := f.functionFieldMap.hom.toAlgebra
  have size : finrank B.functionField T.functionField = 2 := by
    rw [← two, horizontal_eq]
    exact Algebra.finrank_eq_of_equiv_equiv f.functionFieldMap.hom.rangeRestrictFieldEquiv
      (RingEquiv.refl _) rfl
  have : Algebra.IsQuadraticExtension B.functionField T.functionField := ⟨size⟩
  let tr := Algebra.trace B.functionField T.functionField
  have pos : 0 < horizontalDegree f := by rw [two]; decide
  have van : tr x = 0 := by
    by_contra bad
    obtain ⟨c, hc⟩ := constant_of_regular const (w := tr x) fun t ↦
      RegularOver.trace (f := f) (k := k) (j := t) (z := x) (fun i _ ↦ reg i) pos
    have low (t : CodimensionOnePoint B) (z) (hz : RegularOver f t z) (nz : l.q z ≠ 0) :
        0 ≤ B.ord (l.q z) (t : B) + (0 : SchemeWeilDivisor B) t := by
      obtain ⟨u, eq⟩ := rep z
      have e : tr z = l.q z * tr x := by
        change z = algebraMap B.functionField T.functionField u + l.q z • x at eq
        conv_lhs => rw [eq, map_add, _root_.map_smul]
        unfold tr
        rw [Algebra.trace_algebraMap, size, nsmul_eq_mul, CharP.cast_eq_zero _ 2,
          zero_mul, zero_add, smul_eq_mul]
      have good : 0 ≤ B.ord (tr z) (t : B) := hz.trace (k := k) pos
      rw [e, Scheme.ord_mul nz bad, ← hc, order_constant] at good
      exact good
    have bound := l.euler_le base two const j le_rfl low
    rw [map_zero] at bound
    omega
  obtain ⟨w, hw⟩ : ∃ w, x ^ 2 = f.functionFieldMap.hom w := by
    refine ⟨-Algebra.norm B.functionField x, ?_⟩
    rw [Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm B.functionField,
      show Algebra.trace B.functionField T.functionField x = 0 from van, zero_smul, zero_sub,
      map_neg]
    rfl
  obtain ⟨a, ha⟩ := constant_of_regular const (w := w) fun t ↦ by
    apply (regular_over_pull (k := k) f t w).mp
    rw [← hw]
    intro i _
    rw [Scheme.ord_pow]
    exact mul_nonneg (Int.natCast_nonneg _) (reg i)
  rw [← ha, f.functionFieldMap_algebraMap k] at hw
  refine ⟨a, x, l, fun c eq ↦ nc c ?_, hw, rep⟩
  apply frobenius_inj T.functionField 2
  rw [frobenius_def, frobenius_def, hw, eq, map_pow]

theorem quadratic_defect :
    ∃ a : k, (∀ c : k, a ≠ c ^ 2) ∧ ∀ N : SchemeWeilDivisor B, 0 ≤ N →
      (∀ (t : CodimensionOnePoint B) (u v : B.functionField),
        0 ≤ B.ord (u ^ 2 + v ^ 2 * algebraMap k B.functionField a) (t : B) →
        0 ≤ B.ord v (t : B) + N t) →
      curveEuler k T + 2 * (Scheme.genus k B : ℤ) - 2 ≤ baseDegree k N := by
  have := charP_of_injective_ringHom (algebraMap k T.functionField).injective 2
  have := over_curve_finite f base
  have : f.IsOver (Spec (.of k)) := ⟨base⟩
  obtain ⟨a, x, l, ne, sq, rep⟩ := quadratic_constant base two const gen large j
  refine ⟨a, ne, fun N eff bound ↦ l.euler_le base two const j eff fun t z reg _ ↦ ?_⟩
  obtain ⟨u, eq⟩ := rep z
  apply bound t u
  apply (regular_over_pull (k := k) f t _).mp
  have e : f.functionFieldMap.hom (u ^ 2 + l.q z ^ 2 * algebraMap k B.functionField a) =
      z ^ 2 := by
    conv_rhs => rw [eq, CharTwo.add_sq, mul_pow, sq]
    rw [map_add, map_mul, map_pow, map_pow, f.functionFieldMap_algebraMap k]
  rw [e]
  intro i hi
  rw [Scheme.ord_pow]
  exact mul_nonneg (Int.natCast_nonneg _) (reg i hi)

end Surfaces.Eff
