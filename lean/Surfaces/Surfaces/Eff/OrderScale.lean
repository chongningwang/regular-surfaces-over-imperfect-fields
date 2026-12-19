/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PoleData
public import Surfaces.Eff.FiberWeight

/-! # Orders under a dominant morphism

At a prime above a prime, valuation is multiplied by the positive
order of a pulled-back parameter. At a prime above the generic
point every pulled-back rational function has order zero.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Canonical

variable {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]

theorem uniformizing_function (i : CodimensionOnePoint X) :
    ∃ t : X.functionField, t ≠ 0 ∧ X.ord t (i : X) = 1 := by
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk (i : X))
  exact ⟨_, Scheme.algebraMap_functionField_ne_zero ht.ne_zero,
    Scheme.ord_algebraMap_irreducible ht⟩

variable [IsIntegral Y] (g : X ⟶ Y) [IsDominant g] (i : CodimensionOnePoint X)

omit [IsNormalScheme X] in
theorem order_generic (gen : g i = genericPoint Y) (z : Y.functionField) :
    X.ord (g.functionFieldMap.hom z) (i : X) = 0 := by
  have reg (w : Y.functionField) : 0 ≤ X.ord (g.functionFieldMap.hom w) (i : X) := by
    apply regular_order i
    apply pull_regular
    rw [gen]
    exact ⟨w, by
      simp only [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl,
        CommRingCat.hom_id, RingHom.id_apply]⟩
  have inv := reg z⁻¹
  rw [map_inv₀, Scheme.ord_inv, neg_nonneg] at inv
  exact le_antisymm inv (reg z)

variable [IsNoetherian Y] [IsNormalScheme Y]

omit [IsNormalScheme X] in
theorem order_pull_zero (codim : Order.coheight (g i) = 1) (z : Y.functionField)
    (unit : Y.ord z (g i) = 0) : X.ord (g.functionFieldMap.hom z) (i : X) = 0 := by
  have reg (w : Y.functionField) (hw : 0 ≤ Y.ord w (g i)) :
      0 ≤ X.ord (g.functionFieldMap.hom w) (i : X) :=
    regular_order i (pull_regular g i ((mem_localRing_iff ⟨_, codim⟩ w).mpr hw))
  have inv := reg z⁻¹ (by rw [Scheme.ord_inv, unit, neg_zero])
  rw [map_inv₀, Scheme.ord_inv, neg_nonneg] at inv
  exact le_antisymm inv (reg z unit.ge)

theorem order_scale (j : CodimensionOnePoint Y) (eq : g i = j) :
    ∃ e : ℤ, 0 < e ∧ ∀ z : Y.functionField,
      X.ord (g.functionFieldMap.hom z) (i : X) = e * Y.ord z (j : Y) := by
  have codim : Order.coheight (g i) = 1 := eq.symm ▸ j.property
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ codim
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (Y.presheaf.stalk (g i))
  let u := algebraMap _ Y.functionField t
  have nz : u ≠ 0 := Scheme.algebraMap_functionField_ne_zero ht.ne_zero
  have one : Y.ord u (g i) = 1 := Scheme.ord_algebraMap_irreducible ht
  let e := X.ord (g.functionFieldMap.hom u) (i : X)
  have pos : 0 < e := by
    have nf : g.stalkMap i t ≠ 0 := fun z ↦ ht.ne_zero (g.stalkMap_injective_of_isDominant i
      (z.trans (map_zero (g.stalkMap i).hom).symm))
    have mem : g.stalkMap i t ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (i : X)) :=
      fun h ↦ ht.not_isUnit (isUnit_of_map_unit (g.stalkMap i).hom t h)
    unfold e u
    rw [g.functionFieldMap_algebraMap_stalk]
    exact (Scheme.mem_maximalIdeal_iff_one_le_ord nf).mp mem
  refine ⟨e, pos, fun z ↦ ?_⟩
  by_cases h : z = 0
  · simp [h, Scheme.ord_zero]
  let n := Y.ord z (g i)
  have z0 := order_pull_zero g i codim (z / u ^ n)
    (by rw [Scheme.ord_div _ h (zpow_ne_zero _ nz), Scheme.ord_zpow, one, mul_one, sub_self])
  have inj := g.functionFieldMap.hom.injective
  rw [map_div₀, map_zpow₀, Scheme.ord_div _ ((map_ne_zero_iff _ inj).mpr h)
    (zpow_ne_zero _ ((map_ne_zero_iff _ inj).mpr nz)), Scheme.ord_zpow, sub_eq_zero] at z0
  rw [← eq, z0, mul_comm]

end Surfaces.Eff
