/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlphaLocal

/-! # Canonical correction for a generator with a prescribed twist

At a prime we may translate and rescale a rational generator. The order of
the scale is subtracted before testing effectivity. At equality the local
generator spans the whole normalized ring.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Surfaces.Red.Canonical SchemeWeilDivisor WeilDivisor

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] {E : Type u} [Field E]
  [Algebra E Y.functionField] {ι : Type*} [Fintype ι] {p : ℕ}

/-- A regular tuple after removing a known contribution to the determinant. -/
structure LocalTuple (E : Type u) [Field E] [Algebra E Y.functionField]
    (p : ℕ) (x : ι → Y.functionField) (H : SchemeWeilDivisor Y)
    (t : CodimensionOnePoint Y) (v : ι → Y.functionField) : Prop where
  regular : ∀ i, v i ∈ localRing t
  generate : Algebra.adjoin E (Set.range v) = ⊤
  scale : ∃ u : Y.functionField, u ≠ 0 ∧ Y.ord u (t : Y) = H t ∧
    top E p x = (u ^ (p - 1)) • top E p v

theorem shifted_correction [IsNormalScheme Y] [ExpChar Y.functionField p]
    [FiniteDimensional E Y.functionField] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (bases : LocalBases E Y ι) {D : SchemeWeilDivisor Y} (dual : FiniteDuality E D)
    (x : ι → Y.functionField) (gen : Algebra.adjoin E (Set.range x) = ⊤)
    (nonzero : ∀ b : ι → Y.functionField, Algebra.adjoin E (Set.range b) = ⊤ → top E p b ≠ 0)
    (H : SchemeWeilDivisor Y) (forms : ∀ t, ∃ v, LocalTuple E p x H t v) :
    ∃ (C : SchemeWeilDivisor Y) (u : Additive Y.functionFieldˣ), 0 ≤ C ∧
      D + (p - 1) • (C + H) = (orders Y).principalDivisor u ∧
      ∀ t, C t = 0 → ∀ v, LocalTuple E p x H t v → Canonical.Generates E (localRing t) v := by
  classical
  obtain ⟨w, hw, ann, test⟩ := relative_of_duality hp ht bases nonzero dual
  obtain ⟨a, rfl⟩ := scalar hp ht gen (nonzero x gen) ann
  have ha : a ≠ 0 := fun e ↦ hw (by rw [e, zero_smul])
  let u := -Additive.ofMul (Units.mk0 _ ha)
  let P := (orders Y).principalDivisor u
  have key (t : CodimensionOnePoint Y) (v : ι → Y.functionField)
      (hv : LocalTuple E p x H t v) :
      ∃ n : ℤ, 0 ≤ n ∧ D t + (↑(p - 1) : ℤ) * (n + H t) = P t ∧
        (n = 0 → Canonical.Generates E (localRing t) v) := by
    obtain ⟨b, base, rat⟩ := bases t
    obtain ⟨d, hd, e⟩ := comparison ht base rat v hv.regular
    obtain ⟨s, ns, hs, comp⟩ := hv.scale
    have nz := nonzero v hv.generate
    have nd : d ≠ 0 := fun he ↦ nz (by rw [e, he, zero_pow (by omega), zero_smul])
    have nv := nonzero b rat
    obtain ⟨g, ng, val, eq⟩ := test t
    have z := local_order hp ht base nv
      (mul_ne_zero (mul_ne_zero ng ha) (pow_ne_zero (p - 1) (mul_ne_zero nd ns)))
      (by intro r; rw [mul_smul, mul_comm d s, mul_pow, mul_smul, mul_smul, ← e,
        ← comp]; exact eq r)
    rw [Scheme.ord_mul (mul_ne_zero ng ha) (pow_ne_zero _ (mul_ne_zero nd ns)),
      Scheme.ord_mul ng ha, Scheme.ord_pow, Scheme.ord_mul nd ns, hs, val] at z
    have pv : P t = -Y.ord a (t : Y) := by
      change coeff P t = _
      rw [show P = _ from rfl, OrderSystem.coeff_principalDivisor, OrderSystem.ofScheme_ord,
        show u = _ from rfl, map_neg, orderAt_apply]
      rfl
    refine ⟨Y.ord d (t : Y), regular_order t hd, by omega, fun zero ↦ ?_⟩
    have := IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
    have unit : d⁻¹ ∈ localRing t :=
      Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (by rw [Scheme.ord_inv, zero, neg_zero])
    obtain ⟨τ, act, f⟩ := dual
    obtain ⟨g, -, -, crit⟩ := f t
    exact primitive_generators hp ht hv.generate hv.regular nz base rat e
      (by rw [← inv_pow]; exact (localRing t).pow_mem unit _) τ act g crit
  let C := (P - D).mapRange (fun n ↦ n / (↑(p - 1) : ℤ)) (by simp) - H
  have coeffC (t : CodimensionOnePoint Y) (v : ℤ)
      (h : D t + (↑(p - 1) : ℤ) * (v + H t) = P t) : C t = v := by
    change (P t - D t) / (↑(p - 1) : ℤ) - H t = v
    rw [← h, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by omega), add_sub_cancel_right]
  refine ⟨C, u, (WeilDivisor.nonneg_iff _).mpr ?_, ?_, ?_⟩
  · intro t
    obtain ⟨v, hv⟩ := forms t
    obtain ⟨n, pos, eq, -⟩ := key t v hv
    change 0 ≤ C t
    rwa [coeffC t _ eq]
  · ext t
    obtain ⟨v, hv⟩ := forms t
    obtain ⟨n, -, eq, -⟩ := key t v hv
    change D t + (↑(p - 1) : ℤ) * (C t + H t) = P t
    rwa [coeffC t _ eq]
  · intro t zero v hv
    obtain ⟨n, -, eq, h⟩ := key t v hv
    exact h ((coeffC t _ eq).symm.trans zero)

end Surfaces.Eff
