/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PolynomialChart
public import TauCeti.RingTheory.RegularLocalRing.Normal

/-! # Integral closure of an affine chart in the twisted extension

The root generates a polynomial localization before normalization. Its
fraction field is the whole extension, so regularity identifies it with
the integral closure.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open scoped nonZeroDivisors

namespace Twist

variable {B : Type*} [CommRing B] {E F : Type*} [Field E] [Field F]
  [Algebra B E] [IsFractionRing B E] [Algebra E F] [Algebra B F] [IsScalarTower B E F]
  {w : F}

theorem fraction [Nontrivial B] (E : Type*) [Field E] [Algebra B E] [IsFractionRing B E]
    [Algebra E F] [IsScalarTower B E F] (gen : Algebra.adjoin E {w} = ⊤) :
    IsFractionRing (Algebra.adjoin B {w}) F := by
  let T := Algebra.adjoin B {w}
  apply IsFractionRing.of_field
  intro x
  have mem : x ∈ Algebra.adjoin E ({w} : Set F) := by rw [gen]; trivial
  suffices ∃ a b : T, b.val ≠ 0 ∧ x = a.val / b.val by
    obtain ⟨a, b, _, e⟩ := this
    exact ⟨a, b, e⟩
  induction mem using Algebra.adjoin_induction with
  | mem z hz =>
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨⟨_, Algebra.subset_adjoin (Set.mem_singleton _)⟩, 1, one_ne_zero, (div_one _).symm⟩
  | algebraMap r =>
    obtain ⟨a, b, nb, rfl⟩ := IsFractionRing.div_surjective B r
    refine ⟨algebraMap B T a, algebraMap B T b, ?_, ?_⟩
    · change algebraMap B F b ≠ 0
      rw [IsScalarTower.algebraMap_apply B E F]
      exact (map_ne_zero_iff _ (algebraMap E F).injective).mpr
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors nb)
    change _ = algebraMap B F a / algebraMap B F b
    rw [map_div₀, IsScalarTower.algebraMap_apply B E F, IsScalarTower.algebraMap_apply B E F]
  | add x y _ _ hx hy =>
    obtain ⟨a, b, nb, rfl⟩ := hx
    obtain ⟨c, d, nd, rfl⟩ := hy
    exact ⟨a * d + b * c, b * d, mul_ne_zero nb nd, div_add_div _ _ nb nd⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, nb, rfl⟩ := hx
    obtain ⟨c, d, nd, rfl⟩ := hy
    exact ⟨a * c, b * d, mul_ne_zero nb nd, div_mul_div_comm ..⟩

variable {A : Type*} [CommRing A] [IsDomain A] [IsRegularRing A] [Algebra A B]
  {t : B} {u : Aˣ} {p : ℕ}

theorem regular_adjoin (h : Chart A t) (inj : Function.Injective (algebraMap B F))
    (rel : algebraMap B F t = w ^ p * algebraMap B F (algebraMap A B u)) :
    IsRegularRing (Algebra.adjoin B {w}) := by
  let T := Algebra.adjoin B {w}
  let z : T := ⟨w, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let _ := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B T := .of_algebraMap_eq' rfl
  have e : algebraMap B T t = z ^ p * algebraMap A T u := Subtype.ext rel
  have gen : Algebra.adjoin B {z} = ⊤ := by
    have eq : ({z} : Set T) = Subtype.val ⁻¹' ({w} : Set F) := by
      ext a
      exact Subtype.ext_iff
    rw [eq]
    exact Algebra.adjoin_adjoin_coe_preimage
  exact (h.root (fun _ _ e ↦ inj (congrArg Subtype.val e)) e gen).regular

theorem integral_chart (E : Type*) [Field E] [Algebra B E] [IsFractionRing B E]
    [Algebra E F] [IsScalarTower B E F] (gen : Algebra.adjoin E {w} = ⊤)
    (h : Chart A t) (rel : algebraMap B F t = w ^ p * algebraMap B F (algebraMap A B u))
    (hp : 0 < p) :
    IsRegularRing (Algebra.adjoin B {w}) ∧
      ∀ x : F, x ∈ Algebra.adjoin B {w} ↔ _root_.IsIntegral B x := by
  have inj : Function.Injective (algebraMap B F) := by
    rw [IsScalarTower.algebraMap_eq B E F]
    exact (algebraMap E F).injective.comp (IsFractionRing.injective B E)
  have reg := regular_adjoin h inj rel
  have := h.domain
  have := fraction E (B := B) gen
  refine ⟨reg, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · have iw : _root_.IsIntegral B w := by
      apply _root_.IsIntegral.of_pow hp
      have e : w ^ p = algebraMap B F (t * algebraMap A B (u⁻¹ : Aˣ)) := by
        rw [map_mul, rel, mul_assoc, ← map_mul, ← map_mul,
          ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one, mul_one]
      rw [e]
      exact isIntegral_algebraMap
    exact (Algebra.adjoin_le (S := integralClosure B F) (Set.singleton_subset_iff.mpr iw)) hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (hx.tower_top : _root_.IsIntegral (Algebra.adjoin B {w}) x)
  exact hy ▸ y.property

end Twist

end Surfaces.Eff
