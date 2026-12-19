/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.OrderGe

/-! # Evaluating polynomials and reducing at a point

At a closed point the residue of any regular function satisfies a
monic polynomial. This gives an order test for congruence to such a
function on any variety over the curve.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial IsLocalRing

variable {k : Type u} [Field k] {S B : Scheme.{u}} [S.Over (Spec (.of k))]
  [B.Over (Spec (.of k))]

section

variable [IsIntegral S] [IsNoetherian S] [IsNormalScheme S]
  {i : CodimensionOnePoint S} {x y : S.functionField}

theorem OrderGe.polynomial (reg : OrderGe i 0 x) (p : Polynomial k) :
    OrderGe i 0 (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact OrderGe.of_le (order_constant k i a).ge
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial _ _ h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact h.mul_reg reg

theorem OrderGe.congr_polynomial (reg : OrderGe i 0 x) (reg' : OrderGe i 0 y)
    (eq : OrderGe i 1 (x - y)) (p : Polynomial k) : OrderGe i 1 (aeval x p - aeval y p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, sub_self]; exact OrderGe.zero i 1
  | add _ _ hp hq => rw [map_add, map_add, add_sub_add_comm]; exact hp.add hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval y), aeval_X, aeval_X]
    rw [show ∀ u v : S.functionField, u * x - v * y = (u - v) * x + v * (x - y) from
      fun u v ↦ by ring]
    exact (h.mul_reg reg).add ((reg'.polynomial _).reg_mul eq)

end

variable [B.IsCurveOver k] [IsNormalScheme B] [IsNoetherian B]

theorem residue_polynomial (k : Type u) [Field k] {B : Scheme.{u}}
    [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsNormalScheme B] [IsNoetherian B]
    (j : CodimensionOnePoint B) {z : B.functionField} (reg : OrderGe j 0 z) :
    ∃ p : Polynomial k, p.Monic ∧ OrderGe j 1 (aeval z p) := by
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ j.property
  have pos := base_point_pos k j
  rw [base_point_degree, Scheme.Hom.residueDegree_eq_finrank,
    ← Scheme.residueFieldBaseAlgebra_eq_compHom k, Int.natCast_pos] at pos
  have := Module.finite_of_finrank_pos pos
  let A := B.presheaf.stalk (j : B)
  let F := B.residueField j
  let f := IsScalarTower.toAlgHom k A B.functionField
  let g := IsScalarTower.toAlgHom k A F
  obtain ⟨w, rfl⟩ := reg.mem
  obtain ⟨p, monic, zero⟩ := Algebra.IsIntegral.isIntegral (R := k) (g w)
  change aeval (g w) p = 0 at zero
  rw [aeval_algHom_apply] at zero
  refine ⟨p, monic, ?_⟩
  change OrderGe j 1 (aeval (f w) p)
  rw [aeval_algHom_apply]
  intro nz
  have ne : aeval w p ≠ 0 := fun eq ↦ nz (by rw [eq, map_zero])
  exact (Scheme.mem_maximalIdeal_iff_one_le_ord ne).mp ((residue_eq_zero_iff _).mp zero)

variable [IsIntegral S] [IsNoetherian S] [IsNormalScheme S]
  {i : CodimensionOnePoint S} {j : CodimensionOnePoint B} {g : S ⟶ B} [IsDominant g]

theorem pulled_residue_polynomial (base : g ≫ B ↘ Spec (.of k) = S ↘ Spec (.of k))
    (ij : g i = j) {x : S.functionField} {z : B.functionField}
    (reg : OrderGe i 0 x) (rz : OrderGe j 0 z)
    (eq : OrderGe i 1 (x - g.functionFieldMap.hom z)) :
    ∃ p : Polynomial k, p.Monic ∧ OrderGe i 1 (aeval x p) := by
  have : g.IsOver (Spec (.of k)) := ⟨base⟩
  obtain ⟨e, pos, scale⟩ := order_scale g i j ij
  obtain ⟨p, mon, high⟩ := residue_polynomial k j rz
  let h : B.functionField →ₐ[k] S.functionField :=
    ⟨g.functionFieldMap.hom, g.functionFieldMap_algebraMap k⟩
  have rh : OrderGe i 0 (h z) := OrderGe.of_le
    ((scale z).symm ▸ mul_nonneg pos.le rz.nonneg : 0 ≤ S.ord (g.functionFieldMap.hom z) (i : S))
  have hi : OrderGe i 1 (aeval (h z) p) := by
    rw [aeval_algHom_apply]
    intro n
    have ne := (map_ne_zero_iff h h.injective).mp n
    change 1 ≤ S.ord (g.functionFieldMap.hom (aeval z p)) (i : S)
    rw [scale]
    have hp : 0 < B.ord (aeval z p) (j : B) := high ne
    exact mul_pos pos hp
  have b := (OrderGe.congr_polynomial reg rh eq p).add hi
  rw [sub_add_cancel] at b
  exact ⟨p, mon, b⟩

end Surfaces.Eff
