/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlphaCover

/-! # A simple extension of height one containing a prescribed root
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open scoped IntermediateField

variable {k : Type u} [Field k]

theorem simple_root (p : ℕ) [Fact p.Prime] [CharP k p] (b : k) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (B : PowerBasis k L), Frobenius.HeightOne p (algebraMap k L) ∧
        B.gen ^ p = algebraMap k L b := by
  let K := AlgebraicClosure k
  obtain ⟨z, e⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k K b) (Fact.out : p.Prime).pos
  let L := k⟮z⟯
  let B := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := k) z)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have eq : B.gen ^ p = algebraMap k L b := by
    apply L.val.injective
    rw [map_pow]
    change L.val B.gen ^ p = L.val (algebraMap k L b)
    rw [L.val.commutes, show B.gen = _ from IntermediateField.adjoin.powerBasis_gen _]
    exact e
  exact ⟨L, inferInstance, inferInstance, inferInstance, B,
    height_single B.adjoin_gen_eq_top ⟨b, eq.symm⟩, eq⟩

end Surfaces.Eff
