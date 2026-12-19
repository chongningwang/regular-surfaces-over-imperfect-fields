/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.WeightOrder
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Equivalence
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Surfaces.Eff.SpecUnit

/-! # Characters and group-like elements

On the Hopf spectrum we can evaluate a character at each of the two
tensor inclusions and at their product. This gives its comultiplication
without any reducedness or commutativity assumption on the group.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open WithConv TauCeti
open scoped TensorProduct

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [Algebra k B]

namespace IsCharacter

theorem one {H T : Over (Spec (.of k))} [GrpObj H] {χ : Γ(H.left, ⊤)ˣ}
    (a : IsCharacter H χ) :
    unitMap (1 : T ⟶ H).left χ = 1 := by
  have t := a (1 : T ⟶ H) 1
  rw [one_mul] at t
  exact (mul_eq_left.mp t.symm)

variable {χ : Γ(Spec (.of A), ⊤)ˣ}
  (a : IsCharacter ((Spec (.of A)).asOver (Spec (.of k))) χ)

include a

theorem conv (s t : WithConv (A →ₐ[k] B)) :
    (s * t).ofConv (specUnit A χ) = s.ofConv (specUnit A χ) * t.ofConv (specUnit A χ) := by
  have h := a (Spec.mapMulEquiv s) (Spec.mapMulEquiv t)
  rw [← map_mul, CommHopfAlgCat.mapMulEquiv_left, CommHopfAlgCat.mapMulEquiv_left,
    CommHopfAlgCat.mapMulEquiv_left] at h
  have v := congrArg (specUnit B) h
  replace v := v.trans (map_mul (specUnit B) _ _)
  exact (specUnit_map (s * t).ofConv.toRingHom χ).symm.trans
    ((congrArg Units.val v).trans (congrArg₂ (· * ·) (specUnit_map s.ofConv.toRingHom χ)
      (specUnit_map t.ofConv.toRingHom χ)))

theorem groupLike : IsGroupLikeElem k (specUnit A χ).val := by
  constructor
  · let i : WithConv (A →ₐ[k] k) := 1
    have h : unitMap (Spec.mapMulEquiv i).left χ = 1 := by
      rw [show i = 1 from rfl, map_one]
      exact a.one
    rw [CommHopfAlgCat.mapMulEquiv_left] at h
    have e := congrArg (specUnit k) h
    replace e := e.trans (map_one (specUnit k))
    exact (specUnit_map i.ofConv.toRingHom χ).symm.trans (congrArg Units.val e)
  · let s : A →ₐ[k] A ⊗[k] A := Algebra.TensorProduct.includeLeft
    let t : A →ₐ[k] A ⊗[k] A := Algebra.TensorProduct.includeRight
    have eq : (toConv s * toConv t).ofConv.toLinearMap = Coalgebra.comul := by
      exact (congrArg ofConv
        (Coalgebra.comul_eq_convMul_includeLeft_includeRight (R := k) (C := A))).symm
    rw [← eq]
    change (toConv s * toConv t).ofConv _ = _
    rw [a.conv]
    exact Algebra.TensorProduct.tmul_mul_tmul _ _ _ _ |>.trans (by simp)

end IsCharacter

end Surfaces.Eff
