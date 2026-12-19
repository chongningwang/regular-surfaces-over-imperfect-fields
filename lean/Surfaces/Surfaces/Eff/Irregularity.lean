/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FirstVanishing

/-! # First cohomology in the presence of torsion

A nontrivial numerically trivial class on a surface of negative
canonical degree forces irregularity. On a positive endpoint choose
a last nonvanishing negative twist. Separately, vanishing on a
prime ideal sheaf detects the constant field of the curve.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules CategoryTheory.ShortComplex Filter

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K T : SchemeWeilDivisor X} {A : Model k}

theorem NegativeTest.trivial (t : NegativeTest h K T) (th : h.SerreTheory K)
    (pos : 0 < chi k (1 : LineBundleClass X)) {L : LineBundleClass X}
    (num : NumTrivial k X L) : L = 1 := by
  obtain ⟨D, rfl⟩ := h.line_surjective L
  have zero := numTrivial_pair h num T
  have rr := h.riemannRoch th.bounds th.dual D
  rw [numTrivial_pair h num] at rr
  obtain ⟨E, eff, eq⟩ := t.effective_of_chi th zero.ge (by omega)
  rw [← eq, effective_zero h eff (eq.symm ▸ num), h.line_zero]

theorem chi_lower (h : RegularSurface k X) (D : SchemeWeilDivisor X) :
    0 ≤ chi k (h.line D) + h.middle D := by
  obtain ⟨L, eq⟩ := mk_surjective (h.line D)
  rw [h.middle_eq L eq, ← eq, chi, eulerCharBelow_mk, Scheme.Modules.eulerCharBelow_succ,
    Scheme.Modules.eulerCharBelow_two]
  simp
  omega

theorem NegativeTest.irregular (t : NegativeTest h K T) (th : h.SerreTheory K)
    {L : LineBundleClass X} (num : NumTrivial k X L) (ne : L ≠ 1) : 0 < h.middle K := by
  have nonpos : chi k (1 : LineBundleClass X) ≤ 0 :=
    le_of_not_gt fun gt ↦ ne (t.trivial th gt num)
  have := h.integral
  let U := InvertibleSheaf.trivial X
  obtain ⟨W, e⟩ := mk_surjective (h.line K)
  have f : LineBundleClass.mk W * LineBundleClass.mk U = h.line K := by rw [e]; exact mul_one _
  have eq : h.middle K = Module.finrank k (Cohomology U.obj 1) := by
    rw [h.middle_eq W e, th.dual W U f 1 (by decide)]
  have u : LineBundleClass.mk U = 1 := rfl
  have one : Module.finrank k (Cohomology U.obj 0) = 1 :=
    finrank_cohomology_zero_trivial_eq_one_of_surjective k h.constants.2
  rw [← u, chi, eulerCharBelow_mk, Scheme.Modules.eulerCharBelow_succ,
    Scheme.Modules.eulerCharBelow_two, one] at nonpos
  simp only [even_two, Even.neg_one_pow, one_mul] at nonpos
  omega

/-- The last nonzero twist has vanishing first cohomology after
multiplication by any integer greater than one. -/
structure LastTwist (h : RegularSurface k X) (H : SchemeWeilDivisor X) (m : ℕ) : Prop where
  positive : 0 < m
  nonzero : 0 < h.middle (m • (-H))
  vanish : ∀ n > m, h.middle (n • (-H)) = 0

theorem LastTwist.frobenius {H : SchemeWeilDivisor X} {p m : ℕ}
    (last : LastTwist h H m) (hp : 1 < p) : h.middle (p • (m • (-H))) = 0 := by
  rw [← mul_smul]
  exact last.vanish _ (lt_mul_of_one_lt_left last.positive hp)

theorem last_of_eventually {H : SchemeWeilDivisor X}
    (vanish : ∀ᶠ n : ℕ in atTop, h.middle (n • (-H)) = 0) (irreg : 0 < h.middle (-H)) :
    ∃ m, LastTwist h H m := by
  classical
  obtain ⟨n, van⟩ := eventually_atTop.mp vanish
  let P (m : ℕ) := 0 < h.middle (m • (-H))
  have p : P 1 := by simpa [P]
  have lt : 1 ≤ n := by
    by_contra! l
    exact p.ne' (van 1 l.le)
  refine ⟨Nat.findGreatest P n, Nat.le_findGreatest lt p, Nat.findGreatest_spec lt p,
    fun j hj ↦ ?_⟩
  by_cases hi : j ≤ n
  · have no : ¬ P j := Nat.findGreatest_is_greatest hj hi
    exact le_antisymm (le_of_not_gt no) (h.middle_nonneg _)
  exact van j (by omega)

theorem PositiveEnd.last (pt : PositiveEnd A) {H : SchemeWeilDivisor A.X}
    (pos : ∀ i, 0 < row A.regular i H) (irreg : 0 < A.regular.middle (-H)) :
    ∃ m, LastTwist A.regular H m :=
  last_of_eventually (pt.vanishing pos) irreg

theorem PositiveEnd.last_canonical (pt : PositiveEnd A) {L : LineBundleClass A.X}
    (num : NumTrivial k A.X L) (ne : L ≠ 1) :
    ∃ m, LastTwist A.regular (-A.K) m := by
  obtain ⟨T, t⟩ := pt.2.2
  apply pt.last pt.anti
  rw [neg_neg]
  exact t.irregular A.serre num ne

theorem weight_of_ideal_vanishing (h : RegularSurface k X) (i : CodimensionOnePoint X)
    (van : h.middle (-primeDiv i) = 0) : weight k i = 1 := by
  let _ := curveOver k i
  let I := prime i
  let N := (h.cartier i).toInvertibleSheaf
  have rep : mk N = h.line (-primeDiv i) := by
    rw [line_neg, primeDiv, h.line_prime, inv_inv]
  rw [h.middle_eq N rep, Nat.cast_eq_zero] at van
  have := h.cohomologyBounds.finite N 1 (by decide)
  have v : Subsingleton (Cohomology N.obj 1) := Module.finrank_zero_iff.mp van
  have z : Subsingleton (Cohomology I.sheaf 1) := by
    change Subsingleton (Cohomology (prime i).sheaf 1)
    rw [← (h.cartier i).toInvertibleSheaf_obj]
    exact v
  have sur : Function.Surjective ⇑(cohomologyMapBaseLinear k X I.toPushforwardSubscheme 0) := by
    rw [coe_cohomologyMapBaseLinear]
    intro y
    exact (exact_cohomologyMap_cohomologyδ I.shortExact_toPushforwardSubscheme 0 1 rfl y).mp
      (Subsingleton.elim _ _)
  have := h.integral
  let U := InvertibleSheaf.trivial X
  have a := cohomologyBaseLinearEquivOfIso k (InvertibleSheaf.trivialObjIsoUnit X) 0
  have b := I.subschemeι.cohomologyPushforwardBaseLinearEquiv k
    (Scheme.Modules.unit I.subscheme) 0
  have c := cohomologyBaseLinearEquivOfIso k (InvertibleSheaf.trivialObjIsoUnit I.subscheme) 0
  have := h.cohomologyBounds.finite U 0 (by decide)
  have := Module.Finite.equiv a
  have le := LinearMap.finrank_le_finrank_of_surjective sur
  have bound : Module.finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) ≤
      Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    c.finrank_eq.le.trans (b.finrank_eq.symm.le.trans (le.trans a.finrank_eq.symm.le))
  rw [finrank_cohomology_zero_trivial_eq_one_of_surjective k h.constants.2] at bound
  have lo := h.weight_positive i
  have hi : weight k i ≤ 1 := Int.ofNat_le.mpr bound
  omega

end Surfaces.Eff
