/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberMultiple
public import Surfaces.Eff.PrimeTransform
public import TauCeti.Topology.Connected.Basic

/-! # The intersection graph of a connected effective divisor

Reassemble an effective Cartier divisor from its prime components.
Connectedness of the support produces chains of positive intersections.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {I : X.IdealSheafData}

include h in
theorem cartier_union [IsIntegral X] [IsNoetherian X] (eff : I.IsEffectiveCartier) :
    (I.support : Set X) = ⋃ i : eff.toCartierDivisor.toWeilDivisor.support,
      ((prime i.val).support : Set X) := by
  classical
  have := h.regularScheme
  have := h.factorial
  let D := eff.toCartierDivisor.toWeilDivisor
  let W := ⋃ i : D.support, ((prime i.val).support : Set X)
  let P (A : SchemeWeilDivisor X) := ∃ (J : X.IdealSheafData) (c : J.IsEffectiveCartier),
    c.toCartierDivisor.toWeilDivisor = A ∧ (J.support : Set X) ⊆ W
  have zero : P 0 := by
    refine ⟨⊤, isEffectiveCartier_top X, ?_, ?_⟩
    · rw [IsEffectiveCartier.toCartierDivisor_top, toWeilDivisor_eq_zero_iff]
    simp [support_top]
  have add {A B} (p : P A) (q : P B) : P (A + B) := by
    obtain ⟨J, c, rfl, hj⟩ := p
    obtain ⟨L, d, rfl, hl⟩ := q
    refine ⟨J * L, TauCeti.isEffectiveCartier_mul c d, ?_, ?_⟩
    · rw [IsEffectiveCartier.toCartierDivisor_mul c d, ← toWeilDivisorHom_apply, map_add,
        toWeilDivisorHom_apply, toWeilDivisorHom_apply]
    rw [support_mul]
    exact Set.union_subset hj hl
  have one (t) (ht : t ∈ D.support) : P (primeDiv t) := by
    refine ⟨prime t, h.cartier t, ?_, Set.subset_iUnion (fun i : D.support ↦
      ((prime i.val).support : Set X)) ⟨t, ht⟩⟩
    rw [primeDiv, WeilDivisor.single_eq_zsmul_ofPoint, one_smul]
    exact toWeilDivisor_toCartierDivisor_vanishingIdeal_closure_singleton t
  have single (t) (ht : t ∈ D.support) (n : ℕ) : P (Finsupp.single t (n : ℤ)) := by
    induction n with
    | zero => simpa using zero
    | succ n ih =>
      rw [Nat.cast_succ, Finsupp.single_add]
      exact add ih (one t ht)
  have nn : 0 ≤ D := (isEffective_iff_toWeilDivisor_nonneg _).mp eff.isEffective_toCartierDivisor
  have sum (s : Finset (CodimensionOnePoint X)) (sub : s ⊆ D.support) :
      P (∑ i ∈ s, Finsupp.single i (D i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have p := single i (sub (Finset.mem_insert_self ..)) (D i).toNat
      rw [Int.toNat_of_nonneg (show 0 ≤ D i from nn i)] at p
      exact add p (ih (Finset.Subset.trans (Finset.subset_insert ..) sub))
  have result : P (D.sum Finsupp.single) := sum D.support (Finset.Subset.refl _)
  rw [Finsupp.sum_single] at result
  obtain ⟨J, c, eq, sub⟩ := result
  rw [(c.toCartierDivisor_eq_iff eff).mp (toWeilDivisor_injective eq)] at sub
  refine Set.Subset.antisymm sub (Set.iUnion_subset fun i x hx ↦ ?_)
  exact ((LinearSystem.prime_mem i.val x).mp hx).mem_closed I.support.isClosed
    ((h.coeff_support eff i.val).mp (Finsupp.mem_support_iff.mp i.property))

theorem linked_cartier [IsIntegral X] [IsNoetherian X] (eff : I.IsEffectiveCartier)
    (conn : _root_.IsPreconnected (I.support : Set X)) :
    Linked h eff.toCartierDivisor.toWeilDivisor := by
  rw [cartier_union h eff] at conn
  intro i j
  have path := conn.transGen_of_iUnion_of_isClosed (locallyFinite_of_finite _)
    (fun t ↦ (prime t.val).support.isClosed) i j
    ⟨_, (prime_contains i.val i.val).mpr rfl⟩ ⟨_, (prime_contains j.val j.val).mpr rfl⟩
  refine Relation.reflTransGen_closed (fun a b hab ↦ ?_) i j path.to_reflTransGen
  rcases eq_or_ne a b with rfl | ne
  · exact .refl
  obtain ⟨x, ha, hb⟩ := hab
  rw [← range_subschemeι] at ha
  obtain ⟨z, rfl⟩ := ha
  exact .single ((h.entry_incidence (Subtype.val_injective.ne ne)).2.2.mpr ⟨z, hb⟩)

end Surfaces.Eff
