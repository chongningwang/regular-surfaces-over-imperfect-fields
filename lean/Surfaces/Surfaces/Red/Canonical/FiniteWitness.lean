/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Existence

/-! # Descent of a non-reduced generic fibre to a finite extension -/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Surfaces.Red.Canonical

universe u

variable {k K E : Type u} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E] {p : ℕ}

/-- Only finitely many constants occur in a nilpotent tensor. -/
theorem finite_witness (hp : 1 < p) (ht : Frobenius.HeightOne p (algebraMap k K))
    (bad : ¬ _root_.IsReduced (K ⊗[k] E)) :
    ∃ F : IntermediateField k K, FiniteDimensional k F ∧
      Frobenius.HeightOne p (algebraMap k F) ∧ ¬ _root_.IsReduced (F ⊗[k] E) := by
  classical
  have := ht.integral (by omega)
  rw [isReduced_iff_pow_one_lt p hp] at bad
  push Not at bad
  obtain ⟨z, hz, nz⟩ := bad
  let b := Module.Free.chooseBasis k E
  let c := (b.baseChange K).repr z
  let S := c.support.image c
  let F := IntermediateField.adjoin k (S : Set K)
  have fin : FiniteDimensional k F := IntermediateField.finiteDimensional_adjoin
    (fun _ _ ↦ Algebra.IsIntegral.isIntegral _)
  have height : Frobenius.HeightOne p (algebraMap k F) := by
    intro x
    obtain ⟨a, ha⟩ := ht x.val
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨F, fin, height, fun red ↦ ?_⟩
  let v (i : c.support) : F :=
    ⟨c i, IntermediateField.subset_adjoin _ _ (Finset.mem_image_of_mem c i.property)⟩
  let w : F ⊗[k] E := ∑ i : c.support, v i ⊗ₜ[k] b i
  let j : F ⊗[k] E →+* K ⊗[k] E :=
    (Algebra.TensorProduct.map F.val (AlgHom.id k E)).toRingHom
  have inj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap F.val.toLinearMap F.val.injective
  have eq : j w = z := by
    rw [show w = _ from rfl, map_sum]
    change ∑ i : c.support, c i ⊗ₜ[k] b i = z
    rw [Finset.sum_coe_sort c.support (fun i ↦ c i ⊗ₜ[k] b i)]
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Module.Basis.baseChange_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      (b.baseChange K).linearCombination_repr z
  have zero : w = 0 := IsReduced.eq_zero w ⟨p, inj (by rw [map_pow, eq, hz, map_zero])⟩
  exact nz (by rw [← eq, zero, map_zero])

private theorem with_roots [ExpChar k p] {X : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (.of k))] (hp : 1 < p) (bad : ¬ GeometricallyReduced (X ↘ Spec (.of k))) :
    Frobenius.HeightOne p (algebraMap k K) → (∀ c : k, ∃ z : K, z ^ p = algebraMap k K c) →
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F), FiniteDimensional k F ∧
      Frobenius.HeightOne p (algebraMap k F) ∧ ¬ _root_.IsReduced (F ⊗[k] X.functionField) := by
  intro ht roots
  have nr : ¬ _root_.IsReduced (K ⊗[k] X.functionField) := by
    intro red
    apply bad
    rw [geometricallyReduced_iff_functionField, Algebra.isGeometricallyReduced_field_iff]
    exact Frobenius.reduced_extension hp roots red _
  obtain ⟨F, fin, height, nonred⟩ := finite_witness hp ht nr
  exact ⟨F, inferInstance, inferInstance, fin, height, nonred⟩

/-- No finiteness of Frobenius is required to find a finite height-one witness. -/
theorem finite_obstruction [ExpChar k p] {X : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (.of k))] (hp : 1 < p) (bad : ¬ GeometricallyReduced (X ↘ Spec (.of k))) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F), FiniteDimensional k F ∧
      Frobenius.HeightOne p (algebraMap k F) ∧ ¬ _root_.IsReduced (F ⊗[k] X.functionField) := by
  let _ : Algebra k k := (frobenius k p).toAlgebra
  have ht : Frobenius.HeightOne p (algebraMap k k) := fun z ↦ ⟨z, rfl⟩
  exact with_roots hp bad ht (fun c ↦ ⟨c, rfl⟩)

end Surfaces.Red.Canonical
