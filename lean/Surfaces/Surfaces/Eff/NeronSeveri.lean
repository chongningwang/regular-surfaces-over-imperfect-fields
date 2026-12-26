/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FamilyDegree

/-! # From geometric Néron–Severi finiteness to the integral intersection pairing

The classes represented by divisors over the ground field form a subgroup
of the geometric Néron–Severi group. Its quotient by the remaining numerical
relations is exactly the image used to bound sequences of contractions.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Family

/-- The classical finite generation input, only on geometric scalar extensions
of the regular surfaces in the program. The extension need not be reduced. -/
@[expose] def NeronSeveriFinite (k : Type u) [Field k] : Prop :=
  ∀ {X : Scheme.{u}} [X.Over (Spec (.of k))], RegularSurface k X →
    Module.Finite ℤ (NeronSeveri (Extend.base k (AlgebraicClosure k) X))

namespace Family

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X)

/-- Send a Weil divisor to its geometric class modulo algebraic equivalence. -/
@[expose] def classMap :
    SchemeWeilDivisor X →ₗ[ℤ] NeronSeveri (Extend.base k (AlgebraicClosure k) X) :=
  let f : SchemeWeilDivisor X →+ Additive (LineBundleClass (Extend k (AlgebraicClosure k) X)) :=
    { toFun := fun D ↦ Additive.ofMul (pullback (Extend.fst k (AlgebraicClosure k) X) (h.line D))
      map_zero' := by simp
      map_add' := fun D E ↦ by rw [h.line_add, pullback_mul]; rfl }
  (algebraic (Extend.base k (AlgebraicClosure k) X)).mkQ.comp f.toIntLinearMap

theorem ker_le : (classMap h).ker ≤ h.pairing.ker := by
  intro D hd
  apply pairing_zero (K := AlgebraicClosure k) h D
  exact (Submodule.Quotient.mk_eq_zero _).mp hd

/-- The pairing factors through the subgroup coming from the ground field. -/
def evaluate : (classMap h).range →ₗ[ℤ] h.pairing.range :=
  let lift := (classMap h).ker.liftQ h.pairing.rangeRestrict
    (by rw [LinearMap.ker_rangeRestrict]; exact ker_le h)
  lift.comp (classMap h).quotKerEquivRange.symm.toLinearMap

theorem evaluate_class (D : SchemeWeilDivisor X) :
    evaluate h ((classMap h).rangeRestrict D) = h.pairing.rangeRestrict D := by
  unfold evaluate
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [show (classMap h).rangeRestrict D = ⟨classMap h D, LinearMap.mem_range_self _ _⟩ from rfl,
    LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem evaluate_surjective : Function.Surjective (evaluate h) := by
  rintro ⟨_, D, rfl⟩
  exact ⟨_, evaluate_class h D⟩

end Family

theorem NeronSeveriFinite.pairing {k : Type u} [Field k] (ns : NeronSeveriFinite k)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (h : RegularSurface k X) :
    Module.Finite ℤ h.pairing.range := by
  have := ns h
  exact Module.Finite.of_surjective (evaluate h) (evaluate_surjective h)

end Surfaces.Eff
