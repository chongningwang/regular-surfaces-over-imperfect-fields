/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ForgetAction
public import Surfaces.Eff.ProductFibration
public import Surfaces.Eff.CurveWitness

/-! # Extension of the elliptic target and its points
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open ForgetAction
open scoped CategoryTheory.MonObj

variable {k F : Type u} [Field k] [Field F] {E : CommGrp (Over (Spec (.of k)))}

theorem EllipticBase.extend (ell : EllipticBase k E) [GeometricallyIntegral E.X.hom]
    [Algebra k F] : EllipticBase F (change (Spec.algebraMap k F) E) := by
  let _ : E.X.left.Over (Spec (.of k)) := ⟨E.X.hom⟩
  obtain ⟨curve, sm, gen⟩ := ell
  have : IsProper E.X.hom := inferInstanceAs (IsProper (E.X.left ↘ Spec (.of k)))
  have co := exact_of_iso (k := k) (Y := E.X.left)
    (E.X.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤)
  have : IsIntegral (Extend k F E.X.left) := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := E.X.hom)) F (Spec.algebraMap k F)
  let _ := Extend.over k F E.X.left
  obtain ⟨c, eq, -⟩ := curve_change co F
  have smooth : Smooth (Extend.base k F E.X.left) :=
    MorphismProperty.of_isPullback (Extend.square k F E.X.left) sm
  exact ⟨c, smooth, eq.trans gen⟩

theorem EllipticBase.change (ell : EllipticBase k E) [GeometricallyIntegral E.X.hom]
    (v : Spec (.of F) ⟶ Spec (.of k)) : EllipticBase F (ForgetAction.change v E) := by
  let _ := (Spec.preimage v).hom.toAlgebra
  have eq : Spec.algebraMap k F = v := Spec.map_preimage v
  rw [← eq]
  exact ell.extend

theorem nonconstant_extension {S B : Scheme.{u}} (v : B ⟶ S) (G : CommGrp (Over S))
    {C : Over B} (a : (Over.map v).obj C ⟶ G.X) (nc : ¬ (Set.range a.left).Subsingleton) :
    ¬ (Set.range ((points v G C).symm a).left).Subsingleton := by
  intro sub
  apply nc
  let t := (points v G C).symm a
  have h : t.left ≫ Limits.pullback.fst G.X.hom v = a.left :=
    (TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left v G.toGrp C t).symm.trans
      (congrArg Over.Hom.left ((points v G C).apply_symm_apply a))
  rw [← h]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact congrArg (Limits.pullback.fst G.X.hom v)
    (sub (Set.mem_range_self x) (Set.mem_range_self y))

end Surfaces.Eff
