/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveTwist
public import Surfaces.Eff.AlphaRuling

/-! # A positive canonical twist outside the genus-one case

The pullback of the canonical line of the base gives nonvanishing by
Riemann–Roch. If the Euler characteristic is strictly smaller than the
base Euler characteristic, any sufficiently positive line on the base works.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {K R : SchemeWeilDivisor X} {h : RegularSurface k X} {A : Model k}

theorem h0_lower_middle (h : RegularSurface k X) {P : InvertibleSheaf X} (rep : h.line R = mk P)
    (high : chi k (h.line R) < (Module.finrank k (Cohomology P.obj 0) : ℤ)) :
    0 < h.middle R := by
  rw [h.middle_eq P rep.symm]
  rw [rep, chi, eulerCharBelow_mk, Scheme.Modules.eulerCharBelow_succ,
    Scheme.Modules.eulerCharBelow_two] at high
  simp only [even_two, Even.neg_one_pow, one_mul] at high
  omega

namespace NegativeRuling

variable (r : NegativeRuling k X K) (th : h.SerreTheory K)

include r th

theorem choose_line (gen : 0 < Scheme.genus k r.B) :
    ∃ P : InvertibleSheaf r.B, 0 < Module.finrank k (Cohomology P.obj 0) ∧
      0 ≤ eulerDegree k (LineBundleClass.mk P) ∧
      chi k (1 : LineBundleClass X) + eulerDegree k (LineBundleClass.mk P) <
        (Module.finrank k (Cohomology P.obj 0) : ℤ) ∧
      (eulerDegree k (LineBundleClass.mk P) = 0 → Scheme.genus k r.B = 1 ∧
        chi k (1 : LineBundleClass X) = 0) := by
  have bound := r.chi_bound th
  by_cases bad : Scheme.genus k r.B = 1 ∧ chi k (1 : LineBundleClass X) < 0
  · obtain ⟨F, M, _, f⟩ := r.full h
    obtain ⟨P, rfl⟩ := mk_surjective M
    have pos := f.positive
    have z : Module.finrank k (Cohomology (InvertibleSheaf.trivial r.B).obj 0) = 1 :=
      finrank_cohomology_zero_trivial_eq_one_of_surjective k (r.base_constants h).2
    have g := bad.1
    rw [Scheme.genus_def] at g
    have low : eulerDegree k (LineBundleClass.mk P) ≤
        (Module.finrank k (Cohomology P.obj 0) : ℤ) := by
      rw [eulerDegree_mk, InvertibleSheaf.eulerDegree_eq_finrank_sub, z, g]
      omega
    exact ⟨P, by omega, pos.le, by omega, fun e ↦ (pos.ne' e).elim⟩
  obtain ⟨P, deg, count⟩ := canonical_on_curve (r.base_constants h)
  have eq := (eulerDegree_mk k P).trans deg
  exact ⟨P, count.symm ▸ gen, by omega, by omega, by omega⟩

theorem find_twist (gen : 0 < Scheme.genus k r.B) :
    ∃ D : SchemeWeilDivisor X, (∀ i, 0 ≤ D i) ∧ (∃ M, h.line D = LineBundleClass.pullback r.g M) ∧
      (∀ i, 0 ≤ row h i D) ∧ 0 < h.middle D ∧ h.pairing D D = 0 ∧
      (h.pairing K D < 0 ∨ h.pairing K D = 0 ∧ Scheme.genus k r.B = 1 ∧
        chi k (1 : LineBundleClass X) = 0) := by
  obtain ⟨P, pos, nn, high, eq⟩ := r.choose_line th gen
  have c := contraction_h0 r.g r.base P
  let T := (InvertibleSheaf.pullback r.g).obj P
  obtain ⟨D, eff, line⟩ := h.divisor_of_section T (c.symm ▸ pos)
  have rep : h.line D = LineBundleClass.pullback r.g (LineBundleClass.mk P) :=
    line.trans (pullback_mk _ _).symm
  obtain ⟨_, kd, sq, e⟩ := r.degree_on_base th rep
  refine ⟨D, eff, ⟨_, rep⟩, fun i ↦ ?_, h0_lower_middle h line ?_, sq, ?_⟩
  · rw [row, fiber_pairing h r.base rep, fiberDegree_prime]
    exact mul_nonneg (by positivity) nn
  · rw [e]
    exact high.trans_eq (congrArg Nat.cast c.symm)
  rcases nn.eq_or_lt with zero | gt
  · exact .inr ⟨by omega, eq zero.symm⟩
  exact .inl (by omega)

end NegativeRuling

end Surfaces.Eff
