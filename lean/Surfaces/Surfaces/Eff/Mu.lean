/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AffineCharacter

/-! # The tautological character of μₙ

The Hopf algebra is the group algebra on the cyclic group of order n.
No hypothesis on the characteristic is used.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open scoped TensorProduct

noncomputable section

namespace Mu

variable (k : Type u) [Field k] (n : ℕ)

/-- The diagonalizable group with character group ℤ/n. -/
abbrev Ring := MonoidAlgebra k (Multiplicative (ZMod n))

abbrev group := SpecOver k (Ring k n)

instance finite [NeZero n] : IsFinite (group k n).hom := by
  apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap k (Ring k n)))).mpr
  exact RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite k (Ring k n))

/-- The distinguished group-like unit in the coordinate algebra. -/
@[expose] def coord : (Ring k n)ˣ :=
  (MonoidAlgebra.of k _).toHomUnits (Multiplicative.ofAdd 1)

/-- The universal root of unity as a global unit. -/
@[expose] def tautological : Γ((group k n).left, ⊤)ˣ :=
  (specUnit (Ring k n)).symm (coord k n)

theorem coord_order : orderOf (coord k n) = n := by
  rw [← orderOf_units]
  change orderOf (MonoidAlgebra.of k _ (Multiplicative.ofAdd (1 : ZMod n))) = n
  rw [orderOf_injective _ MonoidAlgebra.of_injective, orderOf_ofAdd_eq_addOrderOf,
    ZMod.addOrderOf_one]

@[simp] theorem order : orderOf (tautological k n) = n :=
  ((specUnit (Ring k n)).symm.orderOf_eq _).trans (coord_order k n)

theorem character : IsCharacter (group k n) (tautological k n) := by
  refine character_of_comul _ ?_
  unfold tautological
  rw [MulEquiv.apply_symm_apply]
  let t := Multiplicative.ofAdd (1 : ZMod n)
  change Coalgebra.comul (R := k) (MonoidAlgebra.single t (1 : k)) =
    MonoidAlgebra.single t (1 : k) ⊗ₜ[k] MonoidAlgebra.single t (1 : k)
  rw [MonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul]
  rfl

variable {k n} {T : Over (Spec (.of k))}

@[expose] def value (s : T ⟶ group k n) : Γ(T.left, ⊤)ˣ :=
  unitMap s.left (tautological k n)

@[simp] theorem pow (s : T ⟶ group k n) : value s ^ n = 1 := by
  unfold value
  have e := pow_orderOf_eq_one (tautological k n)
  rw [order] at e
  rw [← map_pow, e, map_one]

@[simp] theorem one : value (1 : T ⟶ group k n) = 1 :=
  IsCharacter.one (H := group k n) (character k n)

@[simp] theorem mul (s t : T ⟶ group k n) : value (s * t) = value s * value t :=
  character k n s t

@[simp] theorem comp {U : Over (Spec (.of k))} (a : U ⟶ T) (s : T ⟶ group k n) :
    value (a ≫ s) = unitMap a.left (value s) := unitMap_comp _ _ _

end Mu

end

end Surfaces.Eff
