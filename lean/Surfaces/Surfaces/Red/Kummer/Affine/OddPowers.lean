/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Affine.Separable

/-! # Descent of odd powers through normalization and localization -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Surfaces.Red.Frobenius

namespace Surfaces.Red.Kummer

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- The exponent may depend on the element, even on a single affine chart. -/
@[expose] def OddPowers (f : A →+* B) : Prop := ∀ b, ∃ n : ℕ, Odd n ∧ ∃ a, f a = b ^ n

theorem OddPowers.pair {f : A →+* B} (h : OddPowers f) (a b : B) :
    ∃ n : ℕ, Odd n ∧ (∃ x, f x = a ^ n) ∧ ∃ y, f y = b ^ n := by
  obtain ⟨m, hm, x, hx⟩ := h a
  obtain ⟨n, hn, y, hy⟩ := h b
  exact ⟨m * n, hm.mul hn, ⟨x ^ n, by rw [map_pow, hx, pow_mul]⟩,
    y ^ m, by rw [map_pow, hy, mul_comm, pow_mul]⟩

theorem OddPowers.integral [Algebra A B] (h : OddPowers (algebraMap A B)) :
    Algebra.IsIntegral A B := by
  constructor
  intro b
  obtain ⟨n, hn, a, ha⟩ := h b
  exact IsIntegral.of_pow hn.pos (ha ▸ isIntegral_algebraMap (R := A) (A := B) (x := a))

theorem OddPowers.surj {f : A →+* B} (h : OddPowers f) (g : B →+* C)
    (onto : Function.Surjective g) : OddPowers (g.comp f) := by
  intro c
  obtain ⟨b, rfl⟩ := onto c
  obtain ⟨n, hn, a, ha⟩ := h b
  exact ⟨n, hn, a, by rw [RingHom.comp_apply, ha, map_pow]⟩

theorem odd_pushout {k K : Type u} [Field k] [Field K] [Algebra k K]
    [IsPurelyInseparable k K] {p : ℕ} [ExpChar k p] (hp : Odd p)
    {R S : CommRingCat.{u}} (a : CommRingCat.of k ⟶ R)
    (b : CommRingCat.of K ⟶ S) (i : R ⟶ S)
    (sq : IsPushout a (CommRingCat.ofHom (algebraMap k K)) i b) : OddPowers i.hom := by
  let : Algebra k R := a.hom.toAlgebra
  let t := CommRingCat.isPushout_tensorProduct k R K
  let e := t.isoIsPushout R _ sq
  intro z
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 z
  obtain ⟨n, y, hy⟩ :=
    IsPurelyInseparable.exists_pow_pow_mem_range_tensorProduct_of_expChar p x
  refine ⟨p ^ n, hp.pow, y, ?_⟩
  have eq := ConcreteCategory.congr_hom (t.inl_isoIsPushout_hom R _ sq) y
  refine eq.symm.trans ?_
  exact (congrArg e.hom hy).trans (map_pow e.hom.hom _ _)

theorem OddPowers.overring [IsDomain A] [IsIntegrallyClosed A]
    {L : Type u} [Field L] [Algebra B L] [IsFractionRing B L]
    {f : A →+* B} (h : OddPowers f) (g : B →+* C) (σ : C →+* L)
    (hs : Function.Injective σ) (comm : ∀ b, σ (g b) = algebraMap B L b)
    (inj : Function.Injective f) (integral : g.IsIntegral) : OddPowers (g.comp f) := by
  let := f.toAlgebra
  let := ((algebraMap B L).comp f).toAlgebra
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hi : Function.Injective (algebraMap A L) :=
    (IsFractionRing.injective B L).comp inj
  let j : FractionRing A →ₐ[A] L :=
    { IsFractionRing.lift hi with commutes' := IsFractionRing.lift_algebraMap hi }
  have h' : OddPowers (algebraMap A B) := h
  have := h'.integral
  intro c
  have int : _root_.IsIntegral B (σ c) := by
    obtain ⟨q, hq, eq⟩ := integral c
    refine ⟨q, hq, ?_⟩
    rw [← RingHom.ext (f := σ.comp g) comm, ← Polynomial.hom_eval₂, eq, map_zero]
  obtain ⟨a, b, _, eq⟩ := IsFractionRing.div_surjective B (σ c)
  obtain ⟨n, hn, ⟨u, hu⟩, v, hv⟩ := h'.pair a b
  have power : ∃ y, j y = σ c ^ n := by
    refine ⟨algebraMap A _ u / algebraMap A _ v, ?_⟩
    rw [← eq, map_div₀, j.commutes, j.commutes, IsScalarTower.algebraMap_apply A B L,
      IsScalarTower.algebraMap_apply A B L, hu, hv, map_pow, map_pow, div_pow]
  obtain ⟨x, hx⟩ := descend_integral j _ (isIntegral_trans _ int) power
  exact ⟨n, hn, x, hs (by rw [RingHom.comp_apply, comm, map_pow]; exact hx)⟩

variable {X Y : Scheme.{u}}

/-- A finite modification embeds on sections in the original function field. -/
theorem odd_chart [IsIntegral X] [IsIntegral Y] (ν : Y ⟶ X) [IsModification ν] [IsFinite ν]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] [Nonempty (ν ⁻¹ᵁ U)]
    [IsDomain A] [IsIntegrallyClosed A] (f : A →+* Γ(X, U)) (inj : Function.Injective f)
    (h : OddPowers f) : OddPowers ((ν.app U).hom.comp f) := by
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsIso ν.functionFieldMap :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (Modification.bijective ν)
  let σ := Y.germToFunctionField (ν ⁻¹ᵁ U) ≫ inv ν.functionFieldMap
  have hs : Function.Injective σ := (ConcreteCategory.bijective_of_isIso
    (inv ν.functionFieldMap)).1.comp
    (Y.germToFunctionField_injective _)
  apply h.overring _ σ.hom hs _ inj (ν.isIntegral_app U hU)
  intro b
  have eq : ν.app U ≫ σ = X.germToFunctionField U := by
    dsimp only [σ]
    rw [← Category.assoc, ← ν.germToFunctionField_functionFieldMap, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  exact congr($eq b)

/-- Stalk elements are fractions on an affine neighborhood. A unit downstairs
can be detected after applying the local homomorphism. -/
theorem odd_stalk (f : Y ⟶ X) (x : Y) {U : X.Opens} (hx : f x ∈ U)
    (aff : IsAffineOpen (f ⁻¹ᵁ U)) (height : OddPowers (f.app U).hom) :
    OddPowers (f.stalkMap x).hom := by
  let V := f ⁻¹ᵁ U
  let y : V := ⟨x, hx⟩
  let _ := Y.presheaf.algebra_section_stalk y
  have := aff.isLocalization_stalk y
  let S := (aff.primeIdealOf y).asIdeal.primeCompl
  intro z
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj S z
  have unit := IsLocalization.map_units (Y.presheaf.stalk x) (show S from b)
  let g := Y.presheaf.germ V x hx
  let d := X.presheaf.germ U (f x) hx
  change z * g b.val = g a at hz
  change IsUnit (g b.val) at unit
  obtain ⟨p, hp, ⟨u, hu⟩, v, hv⟩ := height.pair a b.val
  have map (r : Γ(X, U)) : (f.stalkMap x).hom (d r) = g ((f.app U).hom r) :=
    f.germ_stalkMap_apply U x hx r
  have hv' : (f.stalkMap x).hom (d v) = g b.val ^ p := by rw [map, hv, map_pow]
  have dv := isUnit_of_map_unit (f.stalkMap x).hom _ (hv'.symm ▸ unit.pow p)
  refine ⟨p, hp, d u * ↑dv.unit⁻¹, (unit.pow p).mul_left_inj.mp ?_⟩
  rw [← mul_pow, hz, ← hv', ← map_mul, mul_assoc, dv.val_inv_mul, mul_one, map, hu, map_pow]

end Surfaces.Red.Kummer
