/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NormalPower

/-! # Regularity of the leading coefficient along a Cartier divisor

Normality extends the scaled determinant across closed points.
Only the orders at divisors meeting the given point are relevant.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Retraction Canonical

variable {S : Scheme.{u}} [IsIntegral S] [IsNoetherian S] [IsNormalScheme S]
  {n m : ℕ} {J : MultiDerivation S.functionField n} {i : CodimensionOnePoint S}

theorem JacobianOrder.remove_pole (o : JacobianOrder J i m) {t : S.functionField}
    (ord : S.ord t (i : S) = 1) (y : Fin n → S.functionField) (reg : ∀ l, y l ∈ localRing i) :
    t ^ m * J y ∈ localRing i := by
  by_cases h : J y = 0
  · rw [h, mul_zero]
    exact zero_mem _
  have nt : t ≠ 0 := by
    rintro rfl
    rw [Scheme.ord_zero] at ord
    exact zero_ne_one ord
  rw [mem_localRing_iff, Scheme.ord_mul (pow_ne_zero _ nt) h, Scheme.ord_pow, ord, mul_one]
  exact neg_le_iff_add_nonneg'.mp (o.1 _ reg h)

theorem JacobianOrder.attained (o : JacobianOrder J i m) {t : S.functionField}
    (ord : S.ord t (i : S) = 1) :
    let j := algebraMap (S.presheaf.stalk (i : S)) S.functionField
    ∃ y a, j a = t ^ m * J (j ∘ y) ∧ IsUnit a := by
  intro j
  have nt : t ≠ 0 := by
    rintro rfl
    rw [Scheme.ord_zero] at ord
    exact zero_ne_one ord
  obtain ⟨y, reg, ne, eq⟩ := o.2
  obtain ⟨a, ha⟩ := o.remove_pole ord y reg
  obtain ⟨b, hb⟩ := (mem_localRing_iff i (t ^ m * J y)⁻¹).mpr (by
    rw [Scheme.ord_inv, Scheme.ord_mul (pow_ne_zero _ nt) ne, Scheme.ord_pow, eq, ord]
    simp)
  choose z hz using reg
  have lift : j ∘ z = y := funext hz
  refine ⟨z, a, by rw [lift]; exact ha, isUnit_iff_exists_inv.mpr ⟨b, ?_⟩⟩
  apply IsFractionRing.injective _ S.functionField
  rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ nt) ne)]

variable {I : S.IdealSheafData} [IsIntegral I.subscheme] {eff : I.IsEffectiveCartier}

theorem DivisorFrame.scaled (a : DivisorFrame eff)
    (codim : Order.coheight (I.subschemeι (genericPoint I.subscheme)) = 1)
    (o : JacobianOrder J ⟨_, codim⟩ m)
    (x : I.subscheme) (hx : I.subschemeι x ∈ a.U)
    (away : ∀ l : CodimensionOnePoint S, (l : S) ⤳ I.subschemeι x →
      (l : S) ≠ I.subschemeι (genericPoint I.subscheme) → JacobianOrder J l 0)
    (y : Fin n → ring I.subschemeι) (reg : ∀ l, y l ∈ near I.subschemeι x) :
    let j := fieldMap I.subschemeι
    ∃ b, j b = j a.parameter ^ m * J (j ∘ y) ∧ residue I.subschemeι b ∈ curveRing x := by
  intro j
  let i : CodimensionOnePoint S := ⟨_, codim⟩
  let t := j a.parameter
  have ord : S.ord t (i : S) = 1 := a.order codim
  have nt : t ≠ 0 := by
    rintro h
    rw [h, Scheme.ord_zero] at ord
    exact zero_ne_one ord
  obtain ⟨b, hb⟩ := o.remove_pole ord (j ∘ y) (fun l ↦ ⟨_, rfl⟩)
  refine ⟨b, hb, residue_regular _ _ _ ((near_iff _ _ _).mpr ?_)⟩
  rw [hb]
  apply Scheme.exists_algebraMap_stalk_eq_of_forall_ord_nonneg
  intro l sp
  by_cases eq : l = i
  · subst l
    exact (mem_localRing_iff _ _).mp ⟨b, hb⟩
  have good (z : ring I.subschemeι) (mem : z ∈ near I.subschemeι x) : j z ∈ localRing l := by
    obtain ⟨w, hw⟩ := (near_iff _ _ _).mp mem
    exact ⟨S.presheaf.stalkSpecializes sp w, (Scheme.algebraMap_stalkSpecializes sp w).trans hw⟩
  apply (mem_localRing_iff _ _).mp
  apply (localRing l).mul_mem ((localRing l).pow_mem (good _ (a.regular x hx)) _)
  by_cases zero : J (j ∘ y) = 0
  · rw [zero]
    exact zero_mem _
  exact (mem_localRing_iff _ _).mpr (by
    simpa using (away l sp (Subtype.val_injective.ne eq)).1 (j ∘ y)
      (fun k ↦ good _ (reg k)) zero)

end Surfaces.Eff
