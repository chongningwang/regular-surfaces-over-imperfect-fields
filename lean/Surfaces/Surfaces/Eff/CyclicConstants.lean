/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TwistProjection

/-! # Constants via the rational weight decomposition

Every weight component of a regular global function is regular at
all prime divisors. Its p-th power comes from the base. The calculation
below isolates the obstruction to a nonzero component of positive weight.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Canonical

namespace CyclicCover

variable {K : Type u} [Field K] {S : Scheme.{u}} [IsIntegral S] [S.Over (Spec (.of K))]
  {p : ℕ} {b : S.functionField} {c : CyclicCover p b} [IsNoetherian c.Y]

theorem downstairs (h : RegularVariety K S) {x : S.functionField}
    (reg : ∀ i : CodimensionOnePoint c.Y, c.f.functionFieldMap.hom x ∈ localRing i) :
    ∃ t : K, algebraMap K S.functionField t = x := by
  have := h.regular
  have := h.proper
  have := exact_constants h.constants
  let _ := c.over K
  have := c.proper K
  have : c.f.IsOver (Spec (.of K)) := ⟨rfl⟩
  apply IsIntegrallyClosedIn.algebraMap_eq_of_integral
  let j := c.f.functionFieldAlgHom K
  apply (isIntegral_algHom_iff j j.injective).mp
  apply mem_algebraicClosure_iff'.mp
  apply (constant_criterion (k := K) (K := K) (j x)).mpr
  intro i
  rw [show j = _ from rfl, Scheme.Hom.functionFieldAlgHom_apply]
  exact reg i

theorem Graded.constants (graded : c.Graded) (h : RegularVariety K S) (hp : 0 < p)
    (noWeight : ∀ (i : ℕ), 0 < i → i < p → ∀ a : S.functionField, a ≠ 0 →
      ∀ t : K, algebraMap K S.functionField t ≠ a ^ p * b ^ i) :
    let _ := c.over K
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections K c.Y) := by
  intro _
  let _ := c.f.functionFieldMap.hom.toAlgebra
  have : c.f.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : Nonempty (⊤ : c.Y.Opens) := ⟨⟨genericPoint c.Y, trivial⟩⟩
  let base := Scheme.Modules.baseRingToGlobalSections K c.Y
  refine ⟨base.injective, fun s ↦ ?_⟩
  let x := c.Y.germToFunctionField ⊤ s
  obtain ⟨π, proj, loc⟩ := graded
  let α (i : ℕ) := π (x / c.root ^ i)
  let term (i : ℕ) := c.f.functionFieldMap.hom (α i) * c.root ^ i
  have reg (i : ℕ) (j : CodimensionOnePoint c.Y) : term i ∈ localRing j :=
    (loc j).component (x := x) ⟨_, c.Y.algebraMap_germ_eq_germToFunctionField
      (x := (j : c.Y)) trivial s⟩ i
  have van (i : ℕ) (pos : 0 < i) (lt : i < p) : term i = 0 := by
    have eq : c.f.functionFieldMap.hom (α i ^ p * b ^ i) = term i ^ p := by
      unfold term
      rw [map_mul, map_pow, map_pow, ← c.root_pow, mul_pow, pow_right_comm]
    obtain ⟨t, ht⟩ := downstairs (c := c) h (x := α i ^ p * b ^ i)
      (fun j ↦ eq.symm ▸ (localRing j).pow_mem (reg i j) p)
    have z : α i = 0 := Classical.byContradiction fun ne ↦ noWeight i pos lt _ ne t ht
    unfold term
    rw [z, map_zero, zero_mul]
  have eq : c.f.functionFieldMap.hom (α 0) = x := by
    have sum : ∑ i ∈ Finset.range p, term i = x := proj.expand x
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp)
      (fun i hi ne ↦ van i (Nat.pos_of_ne_zero ne) (Finset.mem_range.mp hi))] at sum
    simpa only [term, pow_zero, mul_one] using sum
  obtain ⟨t, ht⟩ := downstairs (c := c) h (x := α 0) (fun j ↦ by
    simpa only [term, pow_zero, mul_one] using reg 0 j)
  refine ⟨t, c.Y.germToFunctionField_injective _ ?_⟩
  exact (Scheme.baseRingToFunctionField_apply K c.Y t).symm.trans
    ((c.f.functionFieldMap_algebraMap K t).symm.trans
      ((congrArg c.f.functionFieldMap.hom ht).trans eq))

end CyclicCover

end Surfaces.Eff
