/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalCharacter
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.Data.ZMod.Basic

/-! # Recognizing a character from a group-like coordinate
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open scoped TensorProduct

variable {k A B : Type u} [Field k] [CommRing A] [CommRing B]

theorem unitMap_injective_of_iso {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIso g] :
    Function.Injective (unitMap g) := by
  apply Function.LeftInverse.injective (g := unitMap (inv g))
  intro u
  rw [← unitMap_comp, IsIso.inv_hom_id, unitMap_id]

theorem specUnit_mul (f g h : A →+* B) (u : Γ(Spec (.of A), ⊤)ˣ)
    (eq : f (specUnit A u) = g (specUnit A u) * h (specUnit A u)) :
    unitMap (Spec.map (CommRingCat.ofHom f)) u =
      unitMap (Spec.map (CommRingCat.ofHom g)) u * unitMap (Spec.map (CommRingCat.ofHom h)) u := by
  apply (specUnit B).injective
  rw [map_mul]
  apply Units.ext
  rw [Units.val_mul, specUnit_map, specUnit_map, specUnit_map, eq]

theorem IsCharacter.of_mul {H : Over (Spec (.of k))} [GrpObj H] {u : Γ(H.left, ⊤)ˣ}
    (m : unitMap μ[H].left u = unitMap (fst H H).left u * unitMap (snd H H).left u) :
    IsCharacter H u := by
  intro T s t
  change unitMap ((lift s t).left ≫ μ[H].left) u = _
  rw [unitMap_comp, m, map_mul, ← unitMap_comp, ← unitMap_comp, ← Over.comp_left,
    ← Over.comp_left, lift_fst, lift_snd]

theorem character_of_comul [HopfAlgebra k A] (u : Γ(Spec (.of A), ⊤)ˣ)
    (c : Coalgebra.comul (R := k) (specUnit A u).val =
      (specUnit A u).val ⊗ₜ[k] (specUnit A u).val) :
    IsCharacter (SpecOver k A) u := by
  let G := SpecOver k A
  have m : unitMap μ[G].left u = unitMap (fst G G).left u * unitMap (snd G G).left u := by
    apply unitMap_injective_of_iso (pullbackSpecIso k A A).inv
    erw [map_mul, ← unitMap_comp, ← unitMap_comp, ← unitMap_comp]
    change unitMap ((pullbackSpecIso k A A).inv ≫ (pullbackSpecIso k A A).hom ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom k A).toRingHom)) u =
      unitMap ((pullbackSpecIso k A A).inv ≫ Limits.pullback.fst _ _) u *
      unitMap ((pullbackSpecIso k A A).inv ≫ Limits.pullback.snd _ _) u
    rw [Iso.inv_hom_id_assoc, pullbackSpecIso_inv_fst, pullbackSpecIso_inv_snd]
    apply specUnit_mul
    change Coalgebra.comul (R := k) _ = (_ ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] _)
    rw [c, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  exact fun {_} s t ↦ IsCharacter.of_mul m s t

end Surfaces.Eff
