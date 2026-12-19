/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DoubleSystem

/-! # A quadratic basis from an extra constant

A constant outside the ground field generates the double extension
of function fields. In characteristic two either its trace is a unit
at every point, or its square comes from the ground field.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Module Scheme.Modules Canonical

variable {k : Type u} [Field k] {T B : Scheme.{u}} [T.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] [T.IsCurveOver k] [B.IsCurveOver k] [IsNoetherian T] [IsNoetherian B]
  [IsNormalScheme T] [IsNormalScheme B] {f : T ⟶ B} [IsDominant f]

theorem order_constant (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsNoetherian X] [X.Over (Spec (.of k))] (i : CodimensionOnePoint X) (a : k) :
    X.ord (algebraMap k X.functionField a) (i : X) = 0 := by
  have low := regular_order i (constant_mem (i : X) a)
  have inv := regular_order i (constant_mem (i : X) a⁻¹)
  rw [map_inv₀, Scheme.ord_inv, neg_nonneg] at inv
  exact le_antisymm inv low

theorem extra_constant (large : 2 ≤ curveEuler k T) :
    ∃ a : T.functionField, (∀ i : CodimensionOnePoint T, 0 ≤ T.ord a (i : T)) ∧
      ∀ c : k, algebraMap k T.functionField c ≠ a := by
  let V := systemSpace k (0 : SchemeWeilDivisor T)
  have h := curve_system_lower (k := k) (0 : SchemeWeilDivisor T)
  rw [map_zero, zero_add] at h
  let e : V := ⟨1, (mem_systemSpace k _).mpr (by simp [InSystem, Scheme.ord_one])⟩
  have ne : e ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
  have rank : finrank k V ≠ 1 := by change finrank k (systemSpace k _) ≠ 1; omega
  obtain ⟨x, hx⟩ := not_forall.mp (mt (finrank_eq_one_iff_of_ne_zero' e ne).mpr rank)
  have nc (c : k) : algebraMap k T.functionField c ≠ (x : T.functionField) := by
    intro eq
    exact hx ⟨c, Subtype.ext (by simpa [e, Algebra.smul_def] using eq)⟩
  have nz : (x : T.functionField) ≠ 0 := fun h ↦ nc 0 ((map_zero _).trans h.symm)
  exact ⟨x, fun i ↦ by simpa using (mem_systemSpace k _).mp x.property nz i, nc⟩

variable (base : f ≫ B ↘ Spec (.of k) = T ↘ Spec (.of k)) (two : horizontalDegree f = 2)
  (const : Function.Bijective (baseRingToGlobalSections k B))
  {a : T.functionField} (reg : ∀ i : CodimensionOnePoint T, 0 ≤ T.ord a (i : T))
  (nc : ∀ c : k, algebraMap k T.functionField c ≠ a)

include base two const reg nc in
theorem quadratic_coordinate :
    ∃ l : SecondCoordinate k f, ∀ z, ∃ u : B.functionField,
      z = f.functionFieldMap.hom u + f.functionFieldMap.hom (l.q z) * a := by
  have := over_curve_finite f base
  have : f.IsOver (Spec (.of k)) := ⟨base⟩
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower k B.functionField T.functionField :=
    .of_algebraMap_eq fun c ↦ (f.functionFieldMap_algebraMap k c).symm
  have size : finrank B.functionField T.functionField = 2 := by
    rw [← two, horizontal_eq]
    exact Algebra.finrank_eq_of_equiv_equiv f.functionFieldMap.hom.rangeRestrictFieldEquiv
      (RingEquiv.refl _) rfl
  have lin : LinearIndependent B.functionField ![a, (1 : T.functionField)] := by
    apply linearIndependent_fin2.mpr
    refine ⟨one_ne_zero, fun w h ↦ ?_⟩
    change w • (1 : T.functionField) = a at h
    rw [← Algebra.algebraMap_eq_smul_one] at h
    change f.functionFieldMap.hom w = a at h
    obtain ⟨c, rfl⟩ := constant_of_regular const (w := w) (fun j ↦
      (regular_over_pull (k := k) f j w).mp (by rw [h]; exact fun i _ ↦ reg i))
    exact nc c ((f.functionFieldMap_algebraMap k c).symm.trans h)
  let b := Module.Basis.mk lin
    (lin.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, size])).ge
  let q := (b.coord 0).restrictScalars k
  have rep (z : T.functionField) : ∃ u : B.functionField,
      z = f.functionFieldMap.hom u + f.functionFieldMap.hom (q z) * a := by
    refine ⟨b.repr z 1, ?_⟩
    have eq := b.sum_repr z
    rw [Fin.sum_univ_two] at eq
    have bv : ⇑b = ![a, 1] := Module.Basis.coe_mk _ _
    rw [bv, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
      Matrix.cons_val_zero, Algebra.smul_def, mul_one, add_comm] at eq
    exact eq.symm
  refine ⟨⟨q, ?_, ?_⟩, rep⟩
  · intro v z
    exact map_smul (b.coord 0) v z
  intro z hz
  obtain ⟨u, hu⟩ := rep z
  exact ⟨u, by rw [hz, map_zero, zero_mul, add_zero] at hu; exact hu.symm⟩

end Surfaces.Eff
