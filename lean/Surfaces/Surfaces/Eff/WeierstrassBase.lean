/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TorsionQuotient
public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Integral

/-! # Multiplication on a pointed elliptic curve

A Weierstrass atlas supplies the group, geometric integrality and the
finite flat multiplication maps, including in characteristics two and three.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {S : Scheme.{u}}

theorem elliptic_multiplication (E : EllipticCurveGeom S) :
    MultiplicationIsogeny E.toCommGrp := by
  intro n hn
  have pos : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
  have h := (EllipticCurveGeom.isIsogeny_iff _).mp (E.isIsogeny_intCast pos)
  rw [CommGrp.intCast_hom_hom_hom] at h
  exact h

/-- The pointed Weierstrass equation theorem over a field. -/
@[expose] def WeierstrassModels (k : Type u) [Field k] : Prop :=
  ∀ {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [Smooth (C ↘ Spec (.of k))] (z : Spec (.of k) ⟶ C),
    z ≫ C ↘ Spec (.of k) = 𝟙 _ → Scheme.genus k C = 1 →
      Nonempty (PointedWeierstrassAtlas (C ↘ Spec (.of k)) z)

theorem para_of_group (G : Over (Spec (.of k))) [GrpObj G]
    [IsProper G.hom] [GeometricallyIntegral G.hom] : ParaAbelian k G.hom := by
  let v := Spec.algebraMap k (AlgebraicClosure k)
  let B := (Over.pullback v).mapGrp.obj (Grp.mk G)
  exact ⟨inferInstance, B.X, B.grp, Limits.pullback.fst G.hom v,
    inferInstanceAs (IsProper (Limits.pullback.snd G.hom v)),
    inferInstanceAs (GeometricallyIntegral (Limits.pullback.snd G.hom v)),
    IsPullback.of_hasPullback G.hom v⟩

theorem weierstrass_para (E : EllipticCurveGeom (Spec (.of k))) :
    ParaAbelian k E.structureMap := by
  have : IsProper E.toCommGrp.X.hom := E.proper
  have : GeometricallyIntegral E.toCommGrp.X.hom := E.geometricallyIntegral_structureMap
  exact para_of_group E.toCommGrp.X

end Surfaces.Eff
