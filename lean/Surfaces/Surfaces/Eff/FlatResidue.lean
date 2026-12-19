/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PolynomialOrder

/-! # Proportionality at a fiber forces global proportionality

Evaluate a monic polynomial vanishing at the proposed ratio on a
closed fiber. It gives a section of a multiple with a vertical zero,
so it vanishes identically. Exact constants finish the argument.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Polynomial

section

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  {D H : SchemeWeilDivisor X} {x y : X.functionField}

theorem InSystem.mono (sx : InSystem D x) (le : D ≤ H) : InSystem H x :=
  fun nz i ↦ (sx nz i).trans (by rw [add_le_add_iff_left]; exact le i)

theorem InSystem.mul (sx : InSystem D x) (sy : InSystem H y) : InSystem (D + H) (x * y) := by
  apply inSystem_iff.mpr
  intro i
  rw [Finsupp.add_apply, neg_add]
  exact (sx.at_order i).mul (sy.at_order i)

theorem InSystem.add [IsNormalScheme X] (sx : InSystem D x) (sy : InSystem D y) :
    InSystem D (x + y) :=
  inSystem_iff.mpr fun i ↦ (sx.at_order i).add (sy.at_order i)

theorem InSystem.polynomial {k : Type u} [Field k] [X.Over (Spec (.of k))] [IsNormalScheme X]
    (sx : InSystem D x) (eff : ∀ i, 0 ≤ D i) (p : Polynomial k) :
    ∃ n : ℕ, InSystem (n • D) (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨0, fun _ i ↦ ?_⟩
    rw [aeval_C, order_constant, zero_smul, Finsupp.zero_apply, zero_add]
  | add _ _ hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    rw [map_add]
    refine ⟨m + n, ?_⟩
    rw [add_smul]
    exact (hm.mono (le_add_of_nonneg_right (nsmul_nonneg (show 0 ≤ D from eff) n))).add
      (hn.mono (le_add_of_nonneg_left (nsmul_nonneg (show 0 ≤ D from eff) m)))
  | monomial n a h =>
    obtain ⟨m, hm⟩ := h
    use m + 1
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, add_smul, one_smul]
    exact hm.mul sx

end

namespace FlatRuling

variable {k : Type u} [Field k] {A : Model k} {r : NegativeRuling k A.X A.K}
  {D : SchemeWeilDivisor A.X} {i : CodimensionOnePoint A.X} {j : CodimensionOnePoint r.B}
  (a : FlatRuling A r) {x y : A.X.functionField}

include a

theorem proportional (orth : A.regular.pairing D A.K = 0) (sx : InSystem D x)
    (sy : InSystem D y) (ny : y ≠ 0) (ij : r.g i = j) {v : r.B.functionField}
    (rv : OrderGe j 0 v) (eq : OrderGe i 1 (x / y - r.g.functionFieldMap.hom v)) :
    ∃ c : k, c • y = x := by
  have cl : IsClosed {r.g (i : A.X)} := ij.symm ▸ codim_closed k j
  obtain ⟨H, he, ho, ratio⟩ := ratio orth sx sy ny
  have reg : OrderGe i 0 (x / y) := OrderGe.of_le (a.order_zero he ho ratio cl).ge
  obtain ⟨p, mon, van⟩ := pulled_residue_polynomial r.base ij reg rv eq
  obtain ⟨n, valid⟩ := ratio.polynomial he p
  have z := a.order_zero (scaled_effective he n)
    (by rw [map_nsmul, LinearMap.smul_apply, ho, smul_zero]) valid cl
  have integral : _root_.IsIntegral k (x / y) := ⟨p, mon, van.unit zero_lt_one z⟩
  have := exact_constants A.regular.constants
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral integral
  exact ⟨c, by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ ny]⟩

end FlatRuling

end Surfaces.Eff
