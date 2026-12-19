/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteCharacter
public import TauCeti.RingTheory.Etale.Discriminant
public import TauCeti.RingTheory.NormTrace.BaseChange
public import TauCeti.Algebra.HopfAlgebra.Integral
public import TauCeti.Algebra.HopfAlgebra.Antipode
public import TauCeti.Algebra.HopfAlgebra.TensorShear

/-! # Bi-invariance of the trace

The shear (g,h) ↦ (g,gh) is an automorphism over the first factor.
Trace is invariant under this automorphism. Inversion exchanges the
two translation actions. Separability enters only for nonvanishing.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open scoped TensorProduct
open TauCeti.HopfAlgebra

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

namespace HopfTrace

theorem slice (z : A ⊗[k] A) :
    TensorProduct.rid k A ((Algebra.trace k A).lTensor A z) =
      Algebra.trace A (A ⊗[k] A) z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [TauCeti.Algebra.trace_tmul]
    simp [Algebra.smul_def, mul_comm]

theorem left : (Algebra.trace k A).IsLeftInvariantIntegral := by
  let t : A ⊗[k] A ≃ₐ[k] A ⊗[k] A := tensorShearMulRight
  let e : A ⊗[k] A ≃ₐ[A] A ⊗[k] A :=
    { t.toRingEquiv with
      commutes' := fun a ↦ by
        change tensorShearMulRight (R := k) (algebraMap A (A ⊗[k] A) a) = _
        rw [Algebra.TensorProduct.algebraMap_apply, tensorShearMulRight_tmul,
          Bialgebra.comul_one, mul_one] }
  rw [LinearMap.isLeftInvariantIntegral_iff]
  intro x
  have h : e ((1 : A) ⊗ₜ[k] x) = Coalgebra.comul (R := k) x := by
    rw [show e ((1 : A) ⊗ₜ[k] x) = t (1 ⊗ₜ[k] x) from rfl]
    simp [t, ← Algebra.TensorProduct.one_def]
  rw [slice, ← h, Algebra.trace_eq_of_algEquiv, TauCeti.Algebra.trace_baseChange_tmul,
    Algebra.smul_def, mul_one]

theorem right : (Algebra.trace k A).IsRightInvariantIntegral := by
  have h := (left (k := k) (A := A)).comp_antipode
  have e : (Algebra.trace k A).comp (HopfAlgebra.antipode k) = Algebra.trace k A := by
    ext x
    rw [LinearMap.comp_apply, ← antipodeAlgEquiv_apply, Algebra.trace_eq_of_algEquiv]
  rwa [e] at h

theorem ne_zero [Algebra.Etale k A] : Algebra.trace k A ≠ 0 := by
  intro h
  have nd := (TauCeti.Algebra.etale_iff_traceForm_nondegenerate k A).mp inferInstance
  have : Nontrivial A := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  apply one_ne_zero (α := A)
  apply nd.1
  intro x
  rw [Algebra.traceForm_apply, h]
  rfl

end HopfTrace

end Surfaces.Eff
