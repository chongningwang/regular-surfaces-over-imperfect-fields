/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Boundary

/-! # Adjunction for horizontal components on the minimal resolution

If the distinguished component occurs twice, its strict transform need
not a priori have nonnegative square. The exceptional divisor dominates
twice the exceptional part of the total transform after rescaling. This
forces the strict transform to miss the exceptional locus.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {μ : X ⟶ Y} {i : CodimensionOnePoint X}
  {K R E : SchemeWeilDivisor X} {b : ℤ}

/-- Local intersection data for a horizontal component with coefficient b. -/
structure Balance (h : RegularSurface k X) (μ : X ⟶ Y) (K R E : SchemeWeilDivisor X)
    (i : CodimensionOnePoint X) (b : ℤ) : Prop where
  theory : h.SerreTheory K
  min : ∀ j : CodimensionOnePoint X, IsClosed {μ (j : X)} → 0 ≤ row h j K
  residual : StrictPart μ R
  rest : R i = 0
  exceptional : Exceptional.Supported μ E
  effective : ∀ j, 0 ≤ E j
  away : E i = 0
  genus : weight k i ≤ (curveGenus k i : ℤ)
  relation : NumTrivial k X (h.line (K + (b • primeDiv i + R + E)))

namespace Balance

theorem adjunction (s : Balance h μ K R E i b) :
    2 * ((curveGenus k i : ℤ) - weight k i) + (b - 1) * h.entry i i +
      row h i R + row h i E = 0 := by
  have hz := (numTrivial_rows h).mp s.relation i
  rw [map_add, map_add, map_add, map_zsmul, smul_eq_mul, row_prime] at hz
  linarith [s.theory.adjunction i]

theorem simple (s : Balance h μ K R E i 1) :
    (curveGenus k i : ℤ) = weight k i ∧ row h i R = 0 ∧ row h i E = 0 := by
  have a := s.adjunction
  have b := s.genus
  have c := away_nonneg h s.residual.effective s.rest
  have d := away_nonneg h s.effective s.away
  omega

variable [IsModification μ] [IsNoetherian Y] (amp : ∃ a : LineBundleClass Y, a.IsAmple)

include amp in
theorem compare (s : Balance h μ K R E i b) (A : TotalTransform h μ i) :
    ∀ j, 0 ≤ (A.α • E - b • A.V) j := by
  have supp : Exceptional.Supported μ (A.α • E - b • A.V) := by
    intro j hj
    by_contra nc
    have he : E j = 0 := Finsupp.notMem_support_iff.mp fun m ↦ nc (s.exceptional j m)
    have hv : A.V j = 0 := Finsupp.notMem_support_iff.mp fun m ↦ nc (A.exceptional j m)
    exact Finsupp.mem_support_iff.mp hj (by simp [he, hv])
  apply exceptional_effective h amp supp
  intro j hj
  have cl := supp j hj
  have kpos := s.min j cl
  have rpos := away_nonneg h s.residual.effective (s.residual.away j cl)
  have hz := (numTrivial_rows h).mp s.relation j
  have flat := A.flat j cl
  simp only [map_add, map_sub, map_zsmul, smul_eq_mul] at hz flat ⊢
  have e : A.α * row h j E - b * row h j A.V = -(A.α * (row h j K + row h j R)) := by
    linear_combination A.α * hz - b * flat
  rw [e]
  exact neg_nonpos.mpr (mul_nonneg A.positive.le (add_nonneg kpos rpos))

include amp in
theorem double (s : Balance h μ K R E i 2) (A : TotalTransform h μ i) :
    (curveGenus k i : ℤ) = weight k i ∧ row h i R = 0 ∧ row h i E = 0 ∧
      h.entry i i = 0 ∧ row h i A.V = 0 := by
  have low := away_nonneg h (s.compare amp A) (i := i) (by simp [s.away, A.away])
  have pos := A.nonnegative
  simp only [map_sub, map_add, map_zsmul, smul_eq_mul, row_prime] at pos low
  have v := away_nonneg h A.effective A.away
  have nonneg : 0 ≤ h.entry i i + row h i E := by
    apply nonneg_of_mul_nonneg_right _ A.positive
    rw [mul_add]
    omega
  have gen := s.genus
  have r := away_nonneg h s.residual.effective s.rest
  have z := s.adjunction
  have total : h.entry i i + row h i E = 0 := by omega
  have hz := congrArg (A.α * ·) total
  rw [mul_add, mul_zero] at hz
  have he : row h i E = 0 :=
    (mul_eq_zero.mp (show A.α * row h i E = 0 by omega)).resolve_left A.positive.ne'
  omega

end Balance

end Surfaces.Eff
