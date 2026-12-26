/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LocalProbe
public import Surfaces.Eff.RootOrbit

/-! # Affine points of the group of roots of unity -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj


namespace Mu

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {n : ℕ}

noncomputable def scalar (s : SpecOver k R ⟶ group k n) : R := (specUnit R (value s)).val

theorem scalar_pow (s : SpecOver k R ⟶ group k n) : scalar s ^ n = 1 := by
  erw [scalar, ← Units.val_pow_eq_pow_val, ← map_pow, pow, map_one, Units.val_one]

theorem scalar_mul (s t : SpecOver k R ⟶ group k n) : scalar (s * t) = scalar s * scalar t := by
  erw [scalar, mul, map_mul, Units.val_mul]
  rfl

theorem scalar_map (g : Ring k n →ₐ[k] R) : scalar (specMap g) = g (coord k n).val := by
  have h := specUnit_map g.toRingHom (tautological k n)
  rw [tautological, MulEquiv.apply_symm_apply] at h
  exact h

theorem present (s : SpecOver k R ⟶ group k n) : ∃ g : Ring k n →ₐ[k] R, specMap g = s := by
  have w : CommRingCat.ofHom (algebraMap k (Ring k n)) ≫ Spec.preimage s.left =
      CommRingCat.ofHom (algebraMap k R) := by
    erw [← Spec.map_inj, Spec.map_comp, Spec.map_preimage]
    exact Over.w s
  let g : Ring k n →ₐ[k] R :=
    { (Spec.preimage s.left).hom with commutes' := fun x ↦ ConcreteCategory.congr_hom w x }
  exact ⟨g, Over.OverMorphism.ext (Spec.map_preimage s.left)⟩

theorem scalar_inj [NeZero n] : Function.Injective (scalar (k := k) (R := R) (n := n)) := by
  intro s t e
  obtain ⟨f, rfl⟩ := present s
  obtain ⟨g, rfl⟩ := present t
  rw [scalar_map, scalar_map] at e
  apply congrArg specMap
  apply (MonoidAlgebra.lift k R (Multiplicative (ZMod n))).symm.injective
  apply MonoidHom.ext
  intro i
  have w : i = Multiplicative.ofAdd (1 : ZMod n) ^ i.toAdd.val := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    rfl
  rw [w, map_pow, map_pow]
  exact congrArg (· ^ i.toAdd.val) e

theorem scalar_exists [NeZero n] (a : R) (ha : a ^ n = 1) :
    ∃ s : SpecOver k R ⟶ group k n, scalar s = a := by
  have modpow (m : ℕ) : a ^ (m % n) = a ^ m := by
    conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, ha, one_pow, mul_one]
  let g : Multiplicative (ZMod n) →* R :=
    { toFun := fun i ↦ a ^ i.toAdd.val
      map_one' := by simp
      map_mul' := fun i j ↦ by rw [toAdd_mul, ZMod.val_add, modpow, pow_add] }
  refine ⟨specMap (MonoidAlgebra.lift k R _ g), ?_⟩
  rw [scalar_map]
  change MonoidAlgebra.lift k R _ g (MonoidAlgebra.of k _ (Multiplicative.ofAdd 1)) = a
  rw [MonoidAlgebra.lift_of]
  change a ^ (1 : ZMod n).val = a
  rw [← Nat.cast_one (R := ZMod n), ZMod.val_natCast, modpow, pow_one]

end Mu

end Surfaces.Eff
