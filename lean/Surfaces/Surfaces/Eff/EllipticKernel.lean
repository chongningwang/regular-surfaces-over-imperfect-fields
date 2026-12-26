/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.WeierstrassBase
public import Surfaces.Eff.Mu
public import Surfaces.Eff.SteinFactorization
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GlobalSections
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-! # Translation torsors from elliptic isogenies -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {S : Scheme.{u}} {H A B : Over S} [GrpObj H] [GrpObj A] [GrpObj B]

/-- Translation along a homomorphism of group schemes. -/
@[expose] noncomputable def translate (i : H ⟶ A) [IsMonHom i] : PointAction H A where
  act s x := (s ≫ i) * x
  natural t s x := by rw [MonObj.comp_mul, Category.assoc]
  one x := by rw [MonObj.one_comp, one_mul]
  mul s t x := by rw [MonObj.mul_comp, mul_assoc]

theorem kernel_torsor (i : H ⟶ A) [IsMonHom i] (v : A ⟶ B) [IsMonHom v]
    (ker : IsPullback i (toUnit _) v η[B])
    (fin : IsFinite v.left) (fl : Flat v.left) (sur : Surjective v.left) :
    FiniteTorsor (translate i) v := by
  apply FiniteTorsor.of_points fin fl sur
  · intro T s x
    change ((s ≫ i) * x) ≫ v = _
    rw [MonObj.mul_comp, Translation.kernel_point ker, one_mul]
  · intro T x y e
    have hv : (y * x⁻¹) ≫ v = toUnit T ≫ η[B] := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, e, mul_inv_cancel, ← Hom.one_def]
    refine ⟨ker.lift _ _ hv, ?_, ?_⟩
    · change (ker.lift _ _ hv ≫ i) * x = y
      rw [ker.lift_fst, inv_mul_cancel_right]
    · intro s hs
      apply ker.hom_ext _ (toUnit_unique _ _)
      rw [ker.lift_fst]
      exact eq_mul_inv_iff_mul_eq.mpr hs

namespace Elliptic

variable {k : Type u} [Field k] (E : EllipticCurveGeom (Spec (.of k)))

theorem dimension : topologicalKrullDim E.toCommGrp.X.left = 1 :=
  topologicalKrullDim_eq_of_smoothOfRelativeDimension E.structureMap

theorem curve :
    let _ : E.carrier.Over (Spec (.of k)) := ⟨E.structureMap⟩
    E.carrier.IsCurveOver k := by
  intro inst
  have : IsProper (E.carrier ↘ Spec (.of k)) := E.proper
  exact ⟨dimension E⟩

theorem regular : TauCeti.AlgebraicGeometry.IsRegular E.carrier := by
  have : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of k)) := isRegular_Spec (.of k)
  have := SmoothOfRelativeDimension.smooth 1 E.structureMap
  exact TauCeti.AlgebraicGeometry.IsRegular.of_smooth E.structureMap

theorem ample : ∃ L : LineBundleClass E.toCommGrp.X.left, L.IsAmple := by
  let _ : E.carrier.Over (Spec (.of k)) := ⟨E.structureMap⟩
  have := curve E
  have := regular E
  exact SteinFactorization.ample (B := E.carrier) k

theorem constants : IsIso E.toCommGrp.X.hom.appTop := E.isIso_structureMap_app ⊤

end Elliptic

end Surfaces.Eff
