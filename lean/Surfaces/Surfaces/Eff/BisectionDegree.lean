/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SmallDegree
public import Surfaces.Eff.RuledReduction

/-! # The vertical part beside a fixed bisection

The intersection bound holds for every member of the linear system.
The functions in the system all descend to the base of the ruling.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

namespace FixedBisection

variable {k : Type u} [Field k] {A : Model k} {r : NegativeRuling k A.X A.K}
  {D P F : SchemeWeilDivisor A.X} {i : CodimensionOnePoint A.X} (f : FixedBisection A r D i)

include f

theorem residual : 0 ≤ D - primeDiv i ∧ fiberDegree r.g (D - primeDiv i) = 0 := by
  refine ⟨sub_nonneg.mpr (point_le f.effective (by rw [f.coeff]; decide)), ?_⟩
  rw [map_sub, f.total, fiberDegree_prime, f.two]
  norm_num

theorem degree_bound (line : A.regular.line P = 1)
    (eff : ∀ j, 0 ≤ F j) (le : F ≤ D + P) (vert : fiberDegree r.g F = 0) :
    row A.regular i F ≤ 2 * (weight k i - (curveGenus k i : ℤ)) := by
  have pos : ∀ j, 0 ≤ (D + P) j := fun j ↦ (eff j).trans (le j)
  have pol : P⁻ ≤ D := by
    intro j
    rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply]
    have := pos j
    rw [Finsupp.add_apply] at this
    exact sup_le (by omega) (f.effective j)
  have bound := fiberDegree_bound r.g pos i
  have num : NumTrivial k A.X (A.regular.line P) := by rw [line]; exact numTrivial_one
  rw [Finsupp.add_apply, f.coeff, f.two, map_add, f.total,
    fiberDegree_zero A.regular r.base r.ample num] at bound
  have z : (D + P - F - primeDiv i) i = 0 := by
    simp only [Finsupp.sub_apply, Finsupp.add_apply, f.coeff, primeDiv,
      Finsupp.single_eq_same, coeff_zero_of_vertical eff vert (by rw [f.two]; decide : 0 <
        horizontalDegree (onPrime r.g i))]
    have := f.fixed P line pol
    omega
  have zero := (numTrivial_rows A.regular).mp f.canonical i
  rw [map_add] at zero
  have nonneg : 0 ≤ D + P - F - primeDiv i := by
    apply sub_nonneg.mpr
    apply point_le (sub_nonneg.mpr le)
    rw [Finsupp.sub_apply, primeDiv, Finsupp.single_eq_same] at z
    omega
  have nn := away_nonneg A.regular nonneg z
  rw [map_sub, map_sub, map_add, (numTrivial_rows A.regular).mp num, row_prime] at nn
  linarith [A.serre.adjunction i]

theorem pull_bound {W : SchemeWeilDivisor r.B} (line : A.regular.line P = 1)
    (c : CurvePull A.regular r.g W F) (eff : 0 ≤ W) (le : F ≤ D + P) :
    baseDegree k W ≤ weight k i - (curveGenus k i : ℤ) := by
  have bound := f.degree_bound line (c.effective eff) le c.vertical
  change A.regular.pairing (primeDiv i) _ ≤ _ at bound
  rw [c.projection r.base, fiberDegree_prime, f.two] at bound
  omega

theorem descends {x : A.X.functionField} (sec : InSystem D x) :
    ∃ w : r.B.functionField, r.g.functionFieldMap.hom w = x := by
  apply r.function A.regular f.residual.1 f.residual.2
  intro nz j
  by_cases e : j = i
  · subst j
    obtain ⟨P, line, ord⟩ := principal_order A.regular (Units.mk0 _ nz)
    have low := f.fixed P line (sec.poles f.effective ord)
    rw [ord] at low
    rwa [Finsupp.sub_apply, f.coeff, primeDiv, Finsupp.single_eq_same, sub_self, add_zero]
  rw [Finsupp.sub_apply, primeDiv, Finsupp.single_eq_of_ne e, sub_zero]
  exact sec nz j

theorem constant (gen : 0 < Scheme.genus k r.B)
    (low : weight k i - (curveGenus k i : ℤ) ≤ 1)
    {x : A.X.functionField} (sec : InSystem D x) :
    ∃ a : k, algebraMap k A.X.functionField a = x := by
  obtain ⟨w, rfl⟩ := f.descends sec
  obtain ⟨Q, wo⟩ := function_divisor w
  obtain ⟨P, zo⟩ := function_divisor (r.g.functionFieldMap.hom w)
  obtain ⟨F, c⟩ := curve_pull A.regular r.g Q⁻
  have le : F ≤ D + 0 := by rw [add_zero, c.poles wo zo]; exact sec.poles f.effective zo
  have bound := f.pull_bound A.regular.line_zero c (negPart_nonneg Q) le
  obtain ⟨a, rfl⟩ := small_degree_constant (r.base_constants A.regular) gen (negPart_nonneg Q)
    (bound.trans low) (section_of_poles wo)
  have : r.g.IsOver (Spec (.of k)) := ⟨r.base⟩
  exact ⟨a, (r.g.functionFieldMap_algebraMap k a).symm⟩

end FixedBisection

end Surfaces.Eff
