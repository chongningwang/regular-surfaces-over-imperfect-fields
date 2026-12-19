/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FlatTriple
public import Surfaces.Eff.CurveInterpolation

/-! # Saturation at every closed fiber

Divide a regular combination by a parameter on the base, then
interpolate its coefficients modulo simple poles. The resulting
global section belongs to the twist by one fiber, so generic
independence forces every original coefficient to be regular.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

namespace FlatRuling

variable {k : Type u} [Field k] {ι : Type*} [Fintype ι] {A : Model k}
  {r : NegativeRuling k A.X A.K} {D : SchemeWeilDivisor A.X}
  {i : CodimensionOnePoint A.X} {j : CodimensionOnePoint r.B}
  (a : FlatRuling A r) (eff : ∀ t, 0 ≤ D t) (num : NumTrivial k A.X (A.regular.line (A.K + D)))
  (ij : r.g i = j) {x : ι → A.X.functionField} (sec : ∀ t, InSystem D (x t))
  (lin : LinearIndependent k x) (three : Fintype.card ι = 3)

include a ij

theorem pull_away {z : r.B.functionField}
    (reg : ∀ t : CodimensionOnePoint r.B, t ≠ j → OrderGe t 0 z)
    {l : CodimensionOnePoint A.X} (ne : l ≠ i) :
    OrderGe l 0 (r.g.functionFieldMap.hom z) := by
  apply OrderGe.of_le
  rcases generic_or_closed k (r.g l) with gen | cl
  · exact (order_generic r.g l gen z).ge
  let t : CodimensionOnePoint r.B := ⟨_, closed_codim k cl⟩
  have lt : r.g l = t := rfl
  have diff : t ≠ j := by
    intro eq
    have closed : IsClosed {r.g (i : A.X)} := ij.symm ▸ codim_closed k j
    exact ne ((a.minimal.prime closed).2.2 _ (lt.trans ((congrArg Subtype.val eq).trans ij.symm)))
  rw [a.minimal.order_eq A.serre lt]
  exact (reg t diff).nonneg

theorem pull_estimate {z : r.B.functionField} {n : ℤ} (h : OrderGe j n z) :
    OrderGe i n (r.g.functionFieldMap.hom z) := by
  intro ne
  rw [a.minimal.order_eq A.serre ij]
  exact h ((map_ne_zero_iff _ r.g.functionFieldMap.hom.injective).mp ne)

include eff num sec lin three

theorem simple_poles {w : ι → r.B.functionField}
    (h : OrderGe i (-1) (genericSum r.g x w)) (t : ι) : OrderGe j (-1) (w t) := by
  choose z hz reg using fun l ↦ interpolate (r.base_constants A.regular) a.exception.1 j (w l)
  have cl : IsClosed {r.g (i : A.X)} := ij.symm ▸ codim_closed k j
  have diff : OrderGe i (-1) (genericSum r.g x z - genericSum r.g x w) := by
    rw [← show genericSum r.g x (z - w) = genericSum r.g x z - genericSum r.g x w from
      map_sub (sumMap r.base x) z w]
    exact OrderGe.sum fun l _ ↦ (a.pull_estimate ij (hz l)).mul_reg (OrderGe.of_le
      (a.order_zero eff (a.orthogonal num) (sec l) cl).ge)
  have hi := diff.add h
  rw [sub_add_cancel] at hi
  have s : InSystem (primeDiv i + D) (genericSum r.g x z) := by
    apply inSystem_iff.mpr
    intro q
    rw [Finsupp.add_apply, primeDiv]
    by_cases eq : q = i
    · subst q
      rw [Finsupp.single_eq_same, a.no_vertical eff (a.orthogonal num) cl, add_zero]
      exact hi
    rw [Finsupp.single_eq_of_ne eq, zero_add]
    exact OrderGe.sum fun l _ ↦ (a.pull_away ij (reg l) eq).reg_mul ((sec l).at_order q)
  obtain ⟨F, c⟩ := curve_pull A.regular r.g (primeDiv j)
  rw [a.minimal.whole_prime A.serre ij c] at c
  have bound := (a.triple_coefficients eff num sec lin three c s t).at_order j
  rw [primeDiv, Finsupp.single_eq_same] at bound
  have res := bound.sub (hz t)
  rwa [sub_sub_cancel] at res

theorem triple_saturation {w : ι → r.B.functionField}
    (h : OrderGe i 0 (genericSum r.g x w)) (t : ι) : 0 ≤ r.B.ord (w t) (j : r.B) := by
  obtain ⟨u, nu, one⟩ := uniformizing_function j
  have hv : OrderGe j (-1) u⁻¹ := OrderGe.of_le (by rw [Scheme.ord_inv, one])
  have m : OrderGe i (-1) (genericSum r.g x (fun l ↦ u⁻¹ * w l)) := by
    simp only [genericSum, map_mul, mul_assoc, ← Finset.mul_sum]
    exact (a.pull_estimate ij hv).mul_reg h
  have ord := a.simple_poles eff num ij sec lin three m t
  by_cases nz : w t = 0
  · simp [nz, Scheme.ord_zero]
  have le := ord (mul_ne_zero (inv_ne_zero nu) nz)
  rw [Scheme.ord_mul (inv_ne_zero nu) nz, Scheme.ord_inv, one] at le
  omega

omit three in
theorem saturated (small : Fintype.card ι ≤ 3) {w : ι → r.B.functionField}
    (h : OrderGe i 0 (genericSum r.g x w)) (t : ι) : 0 ≤ r.B.ord (w t) (j : r.B) := by
  rcases small.eq_or_lt with e | low
  · exact a.triple_saturation eff num ij sec lin e h t
  exact a.small_saturation eff (a.orthogonal num) ij sec lin (by omega) h t

end FlatRuling

end Surfaces.Eff
