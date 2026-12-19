/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FlatPair

/-! # Independence over the function field of the base

A dependence among three sections would express one in terms of two.
The pair estimate forces the coefficients to be regular everywhere,
contradicting independence over the ground field.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {ι : Type*} [Fintype ι]

section

variable {X B : Scheme.{u}} [IsIntegral X] [IsIntegral B] [X.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] {g : X ⟶ B} [IsDominant g]
  (over : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k)) (x : ι → X.functionField)

@[expose] noncomputable def sumMap (over : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))
    (x : ι → X.functionField) : (ι → B.functionField) →ₗ[k] X.functionField where
  toFun := genericSum g x
  map_add' a b := by simp only [genericSum, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a b := by
    have : g.IsOver (Spec (.of k)) := ⟨over⟩
    simp only [genericSum, Pi.smul_apply, Algebra.smul_def, RingHom.id_apply, map_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [g.functionFieldMap_algebraMap k]

include over in
theorem genericSum_constants (d : ι → k) :
    genericSum g x (fun t ↦ algebraMap k B.functionField (d t)) = ∑ t, d t • x t := by
  have : g.IsOver (Spec (.of k)) := ⟨over⟩
  simp only [genericSum, Algebra.smul_def]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [g.functionFieldMap_algebraMap k]

theorem isolate_sum [DecidableEq ι] {c : ι → B.functionField}
    (z : genericSum g x c = 0) (t : ι) (nz : c t ≠ 0) :
    genericSum g (x ∘ (Subtype.val : {s // s ≠ t} → ι))
      (fun s ↦ -(c t)⁻¹ * c s.val) = x t := by
  rw [genericSum, Fintype.sum_eq_add_sum_subtype_ne _ t] at z
  simp only [genericSum, Function.comp_apply, map_mul, mul_assoc, ← Finset.mul_sum]
  rw [eq_neg_of_add_eq_zero_right z, map_neg, map_inv₀, neg_mul_neg,
    inv_mul_cancel_left₀ ((map_ne_zero_iff _ g.functionFieldMap.hom.injective).mpr nz)]

end

namespace FlatRuling

variable {A : Model k} {r : NegativeRuling k A.X A.K} {D : SchemeWeilDivisor A.X}
  (a : FlatRuling A r) (eff : ∀ i, 0 ≤ D i) (orth : A.regular.pairing D A.K = 0)
  {x : ι → A.X.functionField} (sec : ∀ t, InSystem D (x t)) (lin : LinearIndependent k x)

include a eff orth sec lin

theorem small_constants (small : Fintype.card ι ≤ 2) {c : ι → r.B.functionField}
    (global : InSystem D (genericSum r.g x c)) (l : ι) :
    ∃ b : k, algebraMap k r.B.functionField b = c l := by
  apply constant_of_regular (r.base_constants A.regular)
  intro j
  obtain ⟨i, ij⟩ := r.above A.serre j
  have cl : IsClosed {r.g (i : A.X)} := ij.symm ▸ codim_closed k j
  exact a.small_saturation eff orth ij sec lin small
    (OrderGe.of_le (a.order_zero eff orth global cl).ge) l

theorem generic_injective (small : Fintype.card ι ≤ 3) :
    Function.Injective (sumMap r.base x) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c zero
  funext t
  by_contra bad
  have nz : c t ≠ 0 := bad
  let J := {s // s ≠ t}
  let v : J → ι := Subtype.val
  let w : J → r.B.functionField := fun s ↦ -(c t)⁻¹ * c s.val
  have eq : genericSum r.g (x ∘ v) w = x t := isolate_sum x zero t nz
  have two : Fintype.card J ≤ 2 := by unfold J; rw [card_other]; omega
  have global : InSystem D (genericSum r.g (x ∘ v) w) := eq.symm ▸ sec t
  choose b hb using a.small_constants eff orth (x := x ∘ v) (fun s ↦ sec (v s))
    (lin.comp v Subtype.val_injective) two global
  have e := genericSum_constants r.base (x ∘ v) b
  rw [show (fun t ↦ algebraMap k r.B.functionField (b t)) = w from funext hb, eq] at e
  apply lin.notMem_span t
  rw [e]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨v s, s.property, rfl⟩)

end FlatRuling

end Surfaces.Eff
