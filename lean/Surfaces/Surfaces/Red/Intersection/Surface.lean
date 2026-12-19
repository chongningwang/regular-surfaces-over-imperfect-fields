/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Curve
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Basic

/-! # The integral intersection form on Weil divisors of a regular projective surface -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X)

include h

theorem regularScheme : TauCeti.AlgebraicGeometry.IsRegular X := by
  have := h.proper
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  exact ⟨h.regular⟩

theorem bound (x : X) : Order.coheight x ≤ 2 := by
  have hx := coheight_le_topologicalKrullDim x
  rw [h.dimension] at hx
  exact WithBot.coe_le_coe.mp hx

/-- The reduced closure of a codimension-one point. -/
abbrev prime (i : CodimensionOnePoint X) : X.IdealSheafData :=
  vanishingIdeal ⟨closure {(i : X)}, isClosed_closure⟩

theorem cartier (i : CodimensionOnePoint X) : (prime i).IsEffectiveCartier := by
  have := h.regularScheme
  exact isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular h.bound i.property

theorem curveDim (i : CodimensionOnePoint X) : topologicalKrullDim (prime i).subscheme = 1 := by
  have := h.proper
  have := h.integral
  have eq := coheight_add_height_eq_topologicalKrullDim k (i : X)
  rw [h.dimension, i.property] at eq
  rw [← topologicalKrullDim_range_of_isPreimmersion (prime i).subschemeι,
    range_subschemeι, prime, coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk,
    ← height_eq_topologicalKrullDim_closure_singleton]
  have e : (1 : ℕ∞) + Order.height (i : X) = 2 := WithBot.coe_eq_coe.mp eq
  have e' : Order.height (i : X) = 1 := by
    rw [add_comm] at e
    exact ENat.add_left_injective_of_ne_top (n := 1) (by simp) (e.trans (by norm_num))
  rw [e']
  rfl

/-- Degree of O(j) on the reduced closure of i. -/
@[expose] def entry (i j : CodimensionOnePoint X) : ℤ :=
  letI : (prime i).subscheme.Over (Spec (.of k)) :=
    ⟨(prime i).subschemeι ≫ (X ↘ Spec (.of k))⟩
  intersectionNumber k (prime i).subschemeι (LineBundleClass.mk (h.cartier j).toInvertibleSheaf)⁻¹

theorem entry_incidence {i j : CodimensionOnePoint X} (hne : i ≠ j) :
    h.entry i j = h.entry j i ∧ 0 ≤ h.entry i j ∧
      (0 < h.entry i j ↔ ((prime i).subschemeι ⁻¹' (prime j).support).Nonempty) := by
  have := h.regularScheme
  have := h.proper
  let over (a : CodimensionOnePoint X) : (prime a).subscheme.Over (Spec (.of k)) :=
    ⟨(prime a).subschemeι ≫ (X ↘ Spec (.of k))⟩
  have proper (a : CodimensionOnePoint X) : IsProper ((prime a).subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper ((prime a).subschemeι ≫ (X ↘ Spec (.of k))))
  have dim (a : CodimensionOnePoint X) :
      RelativeDimensionLE 1 ((prime a).subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (h.curveDim a).le
  have finite (a : CodimensionOnePoint X) :=
    Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
      k (X := (prime a).subscheme) (h.curveDim a).le
  have meet := (h.cartier j).comap_subschemeι_vanishingIdeal_closure_singleton_of_ne hne
  have meet' := (h.cartier i).comap_subschemeι_vanishingIdeal_closure_singleton_of_ne hne.symm
  constructor
  · apply intersectionNumber_inv_mk_toInvertibleSheaf_comm k (h.cartier j) (h.cartier i) meet meet'
    exact (Category.assoc ..).symm.trans
      ((congrArg (· ≫ (X ↘ Spec (.of k))) (Limits.pullback.condition ..)).trans (Category.assoc ..))
  · exact ⟨intersectionNumber_inv_mk_toInvertibleSheaf_nonneg k _ (h.cartier j) meet,
      intersectionNumber_inv_mk_toInvertibleSheaf_pos_iff k _ (h.cartier j) meet⟩

theorem entry_facts {i j : CodimensionOnePoint X} (hne : i ≠ j) :
    h.entry i j = h.entry j i ∧ 0 ≤ h.entry i j :=
  ⟨(h.entry_incidence hne).1, (h.entry_incidence hne).2.1⟩

theorem entry_comm (i j : CodimensionOnePoint X) : h.entry i j = h.entry j i := by
  by_cases hij : i = j
  · rw [hij]
  exact (h.entry_facts hij).1

/-- Extend the matrix in both variables by linearity to finitely supported divisors. -/
@[expose] def pairing : SchemeWeilDivisor X →ₗ[ℤ] SchemeWeilDivisor X →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun i ↦ Finsupp.linearCombination ℤ (h.entry i))

theorem pairing_single (i j : CodimensionOnePoint X) (m n : ℤ) :
    h.pairing (Finsupp.single i m) (Finsupp.single j n) = m * n * h.entry i j := by
  simp [pairing, mul_assoc]

theorem pairing_comm (D E : SchemeWeilDivisor X) : h.pairing D E = h.pairing E D := by
  suffices h.pairing = h.pairing.flip from DFunLike.congr_fun (DFunLike.congr_fun this D) E
  ext i j
  simp [pairing, h.entry_comm i j]

end Surfaces.Red.RegularSurface
