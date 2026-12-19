/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CyclicCover
public import Surfaces.Red.Birational

/-! # A root after extending constants forces geometric non-reducedness

The first coordinate of the power basis separates the adjoined root
from the base field, even after tensoring. Frobenius on the tensor
product cannot be injective once the equation already splits downstairs.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open scoped TensorProduct

namespace Twist

variable {K E J : Type*} [Field K] [Field E] [Field J] [Algebra K E] [Algebra K J]
  {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
theorem separate (f : E →ₐ[K] J) (b : let _ := f.toRingHom.toAlgebra; PowerBasis E J)
    (gt : let _ := f.toRingHom.toAlgebra; 1 < b.dim) :
    let _ := f.toRingHom.toAlgebra
    ∃ l : J →ₗ[K] E, l b.gen = 1 ∧ ∀ x, l (f x) = 0 := by
  intro _
  have : IsScalarTower K E J := .of_algebraMap_eq fun a ↦ (f.commutes a).symm
  let i : Fin b.dim := ⟨1, gt⟩
  let o : Fin b.dim := ⟨0, by omega⟩
  let l := b.basis.coord i
  refine ⟨l.restrictScalars K, ?_, fun x ↦ ?_⟩
  · change l b.gen = 1
    rw [← show b.basis i = b.gen by rw [b.basis_eq_pow]; exact pow_one _]
    exact (Module.Basis.coord_apply ..).trans (by rw [b.basis.repr_self, Finsupp.single_eq_same])
  · have h : l 1 = 0 := by
      have ne : o ≠ i := fun e ↦ Nat.zero_ne_one (congrArg Fin.val e)
      rw [← show b.basis o = 1 by rw [b.basis_eq_pow]; exact pow_zero _]
      exact (Module.Basis.coord_apply ..).trans
        (by rw [b.basis.repr_self, Finsupp.single_eq_of_ne ne.symm])
    change l (algebraMap E J x) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

theorem tensor_obstruction (f : E →ₐ[K] J) (l : J →ₗ[K] E) {z : J}
    (one : l z = 1) (zero : ∀ x, l (f x) = 0) {a : E} (eq : z ^ p = f a)
    {Ω : Type*} [Field Ω] [Algebra K Ω] {w : E ⊗[K] Ω} (pow : w ^ p = a ⊗ₜ[K] 1) :
    ¬ Algebra.IsGeometricallyReduced K J := by
  intro red
  have := TauCeti.isReduced_tensorProduct_of_isGeometricallyReduced (k := K) (K := J) Ω
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K J Ω
    (algebraMap K J).injective (algebraMap K Ω).injective
  have := charP_of_injective_ringHom (algebraMap K (J ⊗[K] Ω)).injective p
  let g := Algebra.TensorProduct.map f (AlgHom.id K Ω)
  have h : z ⊗ₜ[K] (1 : Ω) = g w := by
    apply frobenius_inj _ p
    change (Algebra.TensorProduct.includeLeft (S := K) z) ^ p = (g w) ^ p
    rw [← map_pow, ← map_pow, eq, pow]
    rfl
  let d := TensorProduct.map l (LinearMap.id (R := K) (M := Ω))
  have van (x : E ⊗[K] Ω) : d (g x) = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp [d, g, zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, zero_add]
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K E Ω
    (algebraMap K E).injective (algebraMap K Ω).injective
  have e := van w
  rw [← h] at e
  change TensorProduct.map l _ _ = 0 at e
  rw [TensorProduct.map_tmul, one, LinearMap.id_apply] at e
  exact one_ne_zero (α := E ⊗[K] Ω) e

end Twist

theorem CyclicCover.nonreduced {K : Type u} [Field K] {S : Scheme.{u}}
    [S.Over (Spec (.of K))] [IsIntegral S] {p : ℕ} [Fact p.Prime] [CharP K p]
    {b : S.functionField} (c : CyclicCover p b)
    {Ω : Type u} [Field Ω] [Algebra K Ω] {w : S.functionField ⊗[K] Ω}
    (pow : w ^ p = b ⊗ₜ[K] 1) :
    let _ := c.over K
    ¬ GeometricallyReduced (c.Y ↘ Spec (.of K)) := by
  intro _ red
  have : c.f.IsOver (Spec (.of K)) := ⟨rfl⟩
  let _ := c.f.functionFieldMap.hom.toAlgebra
  let f : S.functionField →ₐ[K] c.Y.functionField :=
    ⟨c.f.functionFieldMap.hom, c.f.functionFieldMap_algebraMap K⟩
  obtain ⟨l, one, zero⟩ := Twist.separate f c.basis
    (c.dim.symm ▸ (Fact.out : p.Prime).one_lt)
  exact Twist.tensor_obstruction f l one zero (a := b) c.root_pow pow (reduced_functionField red)

end Surfaces.Eff
