/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Albanese
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint

/-! # One-dimensional para-abelian varieties

Descend smoothness, obtain a rational point over a separably closed
field, and apply the dimension theorem for curve Jacobians to the
identity Albanese morphism.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {P X : Scheme.{u}} {π : P ⟶ Spec (.of k)}

theorem ParaAbelian.smooth (h : ParaAbelian k π) : Smooth π := by
  obtain ⟨_, G, grp, v, prop, gi, t⟩ := h
  let A : AbelianVariety (AlgebraicClosure k) := ⟨G, grp, prop, gi⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) t.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ A.smooth

theorem ParaAbelian.integral (h : ParaAbelian k π) : IsIntegral P := by
  have := h.irreducible
  have := h.smooth
  have := π.isReduced_of_smooth
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem smooth_point [IsSepClosed k] [Nonempty P] (π : P ⟶ Spec (.of k)) [Smooth π] :
    ∃ z : Spec (.of k) ⟶ P, z ≫ π = 𝟙 _ := by
  obtain ⟨_, ⟨z, hz⟩, _⟩ := Dense.nonempty π.denseRange_rationalSections
  exact ⟨z, hz⟩

theorem ParaAbelian.albanese [X.Over (Spec (.of k))]
    (h : ParaAbelian k (X ↘ Spec (.of k))) : Albanese k X (X ↘ Spec (.of k)) (𝟙 X) := by
  refine ⟨h, Category.id_comp _, ?_⟩
  intro Q ρ _ a eq
  exact ⟨a, ⟨eq, Category.id_comp _⟩, fun b hb ↦ (Category.id_comp b).symm.trans hb.2⟩

/-- The dimension of the Jacobian of a smooth pointed curve is its genus. -/
@[expose] def JacobianDimension (k : Type u) [Field k] : Prop :=
  ∀ {X P : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [Smooth (X ↘ Spec (.of k))] (z : Spec (.of k) ⟶ X),
    z ≫ X ↘ Spec (.of k) = 𝟙 _ →
    ∀ (π : P ⟶ Spec (.of k)) (a : X ⟶ P), Albanese k X π a →
      topologicalKrullDim P = Scheme.genus k X

theorem ParaAbelian.curve [IsSepClosed k] (h : ParaAbelian k π)
    (jac : JacobianDimension k) (dim : topologicalKrullDim P = 1) :
    let _ : P.Over (Spec (.of k)) := ⟨π⟩
    ∃ (_ : P.IsCurveOver k) (z : Spec (.of k) ⟶ P), z ≫ π = 𝟙 _ ∧ Scheme.genus k P = 1 := by
  intro o
  have := h.integral
  have : IsProper (P ↘ Spec (.of k)) := h.1
  have : Smooth (P ↘ Spec (.of k)) := h.smooth
  have c : P.IsCurveOver k := ⟨dim⟩
  obtain ⟨z, hz⟩ := smooth_point (P ↘ Spec (.of k))
  refine ⟨c, z, hz, ?_⟩
  exact_mod_cast (jac z hz _ _ (ParaAbelian.albanese (X := P) h)).symm.trans dim

end Surfaces.Eff
