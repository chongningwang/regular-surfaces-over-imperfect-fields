/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.FormRatio

/-! # Detecting the determinant by a nonzero composite -/

open Red61 Red61.Fields Red61.Charts Red61.Contraction Red61.AffineGluing
open Red61.LocalCoordinates Eff SurfaceLib.LineBundle
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.OrderFive.Weight

noncomputable section
set_option backward.isDefEq.respectTransparency false


private local instance : CommRing S.functionField :=
  (inferInstance : Field S.functionField).toCommRing
private local instance : CommRing Y.functionField :=
  (inferInstance : Field Y.functionField).toCommRing
private local instance : Algebra ell S.functionField := functionFieldAlgebra ell sToBase
private local instance : Algebra ell Y.functionField := functionFieldAlgebra ell yToBase

theorem detect (W : InvertibleSheaf Y) (a : yTop ⟶ W.obj) (b : W.obj ⟶ A)
    (h : a ≫ b ≠ 0) : IsIso a := by
  obtain ⟨c, eq, ne, reg⟩ := ratio_unit _ h
  apply schemeModule_isIso_of_stalk_bijective
  intro y
  obtain ⟨x, rfl⟩ := rho_homeomorph.surjective y
  have comp (m : stalk (rho x)) :
      output b x (atStalk a _ m) = c * val _ m :=
    (output_comp a b x m).symm.trans (eq x m)
  constructor
  · intro m n e
    apply val_inj
    apply mul_left_cancel₀ ne
    exact (comp m).symm.trans ((congrArg (output b x) e).trans (comp n))
  obtain ⟨g, _, _, hi, ng⟩ := generator x
  obtain ⟨d⟩ := nonempty_linearEquiv_stalk_of_isInvertible W.obj (rho x)
  let w : fiber W.obj (rho x) := d 1
  have gen (m : fiber W.obj (rho x)) : ∃ r : Y.presheaf.stalk (rho x), r • w = m := by
    obtain ⟨r, rfl⟩ := d.surjective m
    exact ⟨r, (d.map_smul r 1).symm.trans (by rw [smul_eq_mul, mul_one])⟩
  obtain ⟨r, hr⟩ := gen (atStalk a _ g)
  have unit : IsUnit r := by
    have e := comp g
    rw [← hr, output_mul] at e
    have hm : output b x w ∈ (sf x).range := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := (sf x).range.mul_mem hm ((sf x).range.mul_mem (reg x) hi)
    apply isUnit_of_map_unit (rho.stalkMap x).hom r
    apply IsUnit.of_mul_eq_one v
    have inj : Function.Injective (sf x) :=
      sFunctionFieldEquiv.injective.comp (IsFractionRing.injective _ _)
    apply inj
    change sf x (rho.stalkMap x r * v) = _
    rw [map_mul, hv, pull, ← mul_assoc, e, map_one, ← mul_inv, mul_inv_cancel₀ (mul_ne_zero ne ng)]
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp unit
  intro m
  obtain ⟨s, rfl⟩ := gen m
  refine ⟨(s * u) • g, ?_⟩
  rw [modulePresheafStalkMapAddHom_smul]
  change (s * u) • atStalk a _ g = s • w
  rw [← hr, smul_smul, mul_assoc, mul_comm u, hu, mul_one]

end
end Surfaces.Eff.OrderFive.Weight
