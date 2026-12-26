/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveTrace
public import Surfaces.Eff.EllipticKernel
public import Surfaces.Eff.Linearization
public import TauCeti.AlgebraicGeometry.Curves.Genus.ConstantExtension
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth

/-! # The trivial dualizing line on an elliptic curve over a field

The genus of the projective Weierstrass model is computed on its function
field. Transport to the given curve over the ground field and apply the
genus-one trace theorem.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

namespace Elliptic

variable {k : Type u} [Field k]

attribute [local instance high] Scheme.functionFieldBaseAlgebra

/-- The cohomological genus of the smooth projective Weierstrass model. -/
theorem genus_model (W : WeierstrassCurve k) [W.IsElliptic] :
    Scheme.genus k W.projModel = 1 := by
  have : GeometricallyIntegral (W.projModel ↘ Spec (.of k)) := by
    rw [WeierstrassCurve.over_projModel]
    infer_instance
  rw [Scheme.genus_eq_genus_functionField_of_smooth]
  let e := W.projModelFunctionFieldBaseAlgEquiv.symm
  exact (TauCeti.genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes).trans
    W.toAffine.genus_functionField

variable (E : EllipticCurveGeom (Spec (.of k)))

/-- Over a field a single pointed Weierstrass chart suffices. -/
theorem genus_one :
    let _ : E.carrier.Over (Spec (.of k)) := ⟨E.structureMap⟩
    haveI := curve E
    Scheme.genus k E.carrier = 1 := by
  intro inst
  have := curve E
  have : SmoothOfRelativeDimension 1 (E.carrier ↘ Spec (.of k)) := E.smooth
  obtain ⟨W, _, e, he, _⟩ := E.exists_iso_toEllipticCurveGeom
  let i := W.toEllipticCurveGeomIso.symm ≪≫ e
  have sq : IsPullback i.hom (W.projModel ↘ Spec (.of k)) (E.carrier ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    rw [show Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ from Spec.map_id _]
    apply IsPullback.of_horiz_isIso
    constructor
    change W.toEllipticCurveGeomIso.inv ≫ e.hom ≫ E.structureMap = _ ≫ 𝟙 _
    rw [he, ← W.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc,
      Category.comp_id, WeierstrassCurve.over_projModel]
  exact (genus_eq_of_isPullback_of_smooth sq).symm.trans (genus_model W)

/-- The structure sheaf carries a dualizing trace in degree one. -/
theorem top : TopLine 1 E.toCommGrp.X (InvertibleSheaf.trivial E.toCommGrp.X.left) := by
  let _ : E.carrier.Over (Spec (.of k)) := ⟨E.structureMap⟩
  have := curve E
  have := regular E
  have : GeometricallyIntegral (E.carrier ↘ Spec (.of k)) := E.geometricallyIntegral_structureMap
  have c := E.carrier.baseRingToGlobalSections_bijective_of_geometricallyIntegral k
  have dual := genus_one_dual (X := E.carrier) (ample E) c (genus_one E)
  exact ⟨E.proper, dimension E, dual.iso (InvertibleSheaf.trivialObjIsoUnit _)⟩

end Elliptic

end Surfaces.Eff
