/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Existence
public import Surfaces.Red.Duality.Cover
public import Mathlib.RingTheory.Algebraic.Integral

/-! # Duality for finite maps on coherent sheaves and on affine charts -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules
open scoped nonZeroDivisors

namespace Surfaces.Red.Canonical

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))]

/-- For a finite map, the functor represented downstairs by the canonical
sheaf evaluates on the pushforward as the dual of top cohomology upstairs. -/
theorem finite_trace [IsLocallyNoetherian X] (f : Y ⟶ X) [IsFinite f]
    [f.IsOver (Spec (.of k))] {ω : InvertibleSheaf X} (can : IsCanonical k X ω) :
    ∃ tr : Cohomology ω.obj 2 →ₗ[k] k, ∀ M : Y.Modules, ∀ [M.IsFinitePresentation],
      Function.Bijective (fun α : (pushforward f).obj M ⟶ ω.obj ↦
        (tr.comp (cohomologyMapBaseLinear k X α 2)).comp
          (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k M 2).symm.toLinearMap) := by
  obtain ⟨tr, ht⟩ := can
  refine ⟨tr, fun M _ ↦ ?_⟩
  let e := f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k M 2
  exact e.symm.dualMap.bijective.comp (ht ((pushforward f).obj M) inferInstance)

section Rings

variable {A B E L : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [Field E] [Field L] [Algebra A E] [Algebra B L] [Algebra E L] [Algebra A L]
  [IsScalarTower A B L] [IsScalarTower A E L] [IsFractionRing A E] [IsFractionRing B L]
  [FaithfulSMul A B] [Algebra.IsIntegral A B]

/-- Rational extension of a functional from a finite algebra to the fraction field. -/
theorem extend_form (φ : B →ₗ[A] A) :
    ∃! ψ : L →ₗ[E] E, ∀ b, ψ (algebraMap B L b) = algebraMap A E (φ b) := by
  have : Nontrivial A := (algebraMap A E).domain_nontrivial
  have : NoZeroDivisors B :=
    (IsFractionRing.injective B L).noZeroDivisors _ (map_zero _) (map_mul _)
  have h := IsLocalizedModule.isBaseChange A⁰ E (IsScalarTower.toAlgHom A B L).toLinearMap
  let g := (Algebra.linearMap A E).comp φ
  exact ⟨h.lift g, h.lift_eq g, fun ψ eq ↦ h.algHom_ext _ _ fun b ↦
    (eq b).trans (h.lift_eq g b).symm⟩

omit [FaithfulSMul A B] [IsFractionRing B L] in
/-- Normality of A identifies the inverse image of B in E with A. -/
theorem integral_preimage [IsIntegrallyClosed A] (z : E) :
    algebraMap E L z ∈ (algebraMap B L).range ↔ z ∈ (algebraMap A E).range := by
  constructor
  · rintro ⟨b, hb⟩
    let j := IsScalarTower.toAlgHom A E L
    have hi : _root_.IsIntegral A (j z) := by
      change _root_.IsIntegral A (algebraMap E L z)
      rw [← hb]
      exact (Algebra.IsIntegral.isIntegral b).map (IsScalarTower.toAlgHom A B L)
    exact IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algHom_iff j j.injective).mp hi)
  rintro ⟨a, rfl⟩
  exact ⟨algebraMap A B a, (IsScalarTower.algebraMap_apply A B L a).symm.trans
    (IsScalarTower.algebraMap_apply A E L a)⟩

omit [FaithfulSMul A B] [IsFractionRing B L] in
theorem restrict_form [IsIntegrallyClosed A] (ψ : L →ₗ[E] E) :
    IntegralDual (algebraMap B L).range ψ ↔
      ∃ φ : B →ₗ[A] A, ∀ b, ψ (algebraMap B L b) = algebraMap A E (φ b) := by
  constructor
  · intro h
    have mem (b : B) := (integral_preimage (A := A) (B := B) (L := L) _).mp
      (h _ ⟨b, rfl⟩)
    choose v hv using mem
    have inj := IsFractionRing.injective A E
    let φ : B →ₗ[A] A :=
      { toFun := v
        map_add' := fun x y ↦ inj (by rw [map_add, hv, hv, hv, map_add, map_add])
        map_smul' := fun a x ↦ inj (by
          simp only [RingHom.id_apply, smul_eq_mul, map_mul, hv]
          rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
            IsScalarTower.algebraMap_apply A E L, ← Algebra.smul_def, _root_.map_smul,
            smul_eq_mul]) }
    exact ⟨φ, fun b ↦ (hv b).symm⟩
  rintro ⟨φ, eq⟩ _ ⟨b, rfl⟩
  exact (integral_preimage (A := A) _).mpr ⟨φ b, (eq b).symm⟩

/-- The integral rational functionals are precisely Hom_A(B,A). -/
theorem dual_bijection [IsIntegrallyClosed A] :
    ∃ e : (B →ₗ[A] A) ≃ {ψ : L →ₗ[E] E // IntegralDual (algebraMap B L).range ψ},
      ∀ φ b, (e φ).val (algebraMap B L b) = algebraMap A E (φ b) := by
  choose ψ eq uniq using fun φ : B →ₗ[A] A ↦ (extend_form (E := E) (L := L) φ)
  let j (φ : B →ₗ[A] A) : {ψ : L →ₗ[E] E // IntegralDual (algebraMap B L).range ψ} :=
    ⟨ψ φ, (restrict_form (A := A) _).mpr ⟨φ, eq φ⟩⟩
  have bij : Function.Bijective j := by
    constructor
    · intro φ χ h
      ext b
      apply IsFractionRing.injective A E
      rw [← eq, ← eq]
      exact congrArg (fun v ↦ v.val (algebraMap B L b)) h
    rintro ⟨w, hw⟩
    obtain ⟨φ, hφ⟩ := (restrict_form (A := A) w).mp hw
    exact ⟨φ, Subtype.ext (uniq φ w hφ).symm⟩
  exact ⟨Equiv.ofBijective j bij, eq⟩

end Rings

omit [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] in
/-- The actual stalk modules Hom_A(B,A) identify with the local fractional
ideals of D. The same rational trivialization works at every prime. -/
theorem stalk_duality [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    [IsNormalScheme X] [IsNormalScheme Y] (f : Y ⟶ X) [IsDominant f] [IsFinite f]
    {p : ℕ} [ExpChar X.functionField p] (hp : 1 < p)
    (height : ∀ t, Frobenius.HeightOne p (f.stalkMap t).hom) :
    let _ := f.functionFieldMap.hom.toAlgebra
    ∃ (D : SchemeWeilDivisor Y)
      (τ : (Y.functionField →ₗ[X.functionField] X.functionField) ≃ₗ[X.functionField]
        Y.functionField), FiniteDuality X.functionField D ∧
      (∀ (z : Y.functionField) ψ, τ (ψ.comp (LinearMap.mul X.functionField _ z)) = z * τ ψ) ∧
      ∀ t : CodimensionOnePoint Y,
        let A := X.presheaf.stalk (f t)
        let B := Y.presheaf.stalk (t : Y)
        let _ := (f.stalkMap t).hom.toAlgebra
        ∃ (g : Y.functionField) (e : (B →ₗ[A] A) ≃
          {ψ : Y.functionField →ₗ[X.functionField] X.functionField // g * τ ψ ∈ localRing t}),
          g ≠ 0 ∧ Y.ord g (t : Y) = D t ∧
          ∀ φ b, (e φ).val (algebraMap B Y.functionField b) =
            algebraMap A X.functionField (φ b) := by
  intro alg
  obtain ⟨D, dual⟩ := exists_duality f hp height
  obtain ⟨τ, action, test⟩ := dual
  refine ⟨D, τ, ⟨τ, action, test⟩, action, fun t ↦ ?_⟩
  intro A B inst
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (f.stalkMap_injective_of_isDominant t)
  have : Algebra.IsIntegral A B := Frobenius.HeightOne.integral (by omega : 0 < p) (height t)
  let _ := ((algebraMap B Y.functionField).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B Y.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A X.functionField Y.functionField :=
    .of_algebraMap_eq fun a ↦ (f.functionFieldMap_algebraMap_stalk t a).symm
  obtain ⟨g, nz, ord, iff⟩ := test t
  obtain ⟨e, eq⟩ := dual_bijection (A := A) (B := B) (E := X.functionField) (L := Y.functionField)
  exact ⟨g, e.trans (Equiv.subtypeEquivRight iff), nz, ord, eq⟩

end Surfaces.Red.Canonical
