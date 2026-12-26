/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PointCharts

/-! # Comparing total transforms at points of a blowup -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

universe u

private theorem local_compare {X Y : Scheme.{u}} {B : Type u} [CommRing B]
    (j : Spec (.of B) ⟶ X) [Flat j] [IsPreimmersion j] (g : X ⟶ Y) (y : Y)
    (u : Y.presheaf.stalk y →+* B)
    (w : j ≫ g = Spec.map (CommRingCat.ofHom u) ≫ Y.fromSpecStalk y)
    (p : PrimeSpectrum B) (over : g (j p) = y) (I : Y.IdealSheafData) :
    let A := Localization.AtPrime p.asIdeal
    ∃ e : X.presheaf.stalk (j p) ≃+* A,
      ((I.comap g).stalkIdeal (j p)).map e.toRingHom =
        ((I.stalkIdeal y).map u).map (algebraMap B A) := by
  let A := Localization.AtPrime p.asIdeal
  let v := algebraMap B A
  let k := Spec.map (CommRingCat.ofHom v)
  have : Flat k := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ p.asIdeal.primeCompl))
  have : IsPreimmersion k := IsPreimmersion.of_isLocalization p.asIdeal.primeCompl
  have atp : k (closedPoint A) = p := by
    apply PrimeSpectrum.ext
    exact IsLocalization.AtPrime.under_maximalIdeal A p.asIdeal
  let a := k ≫ j
  let φ := CommRingCat.ofHom (v.comp u)
  have comm : a ≫ g = Spec.map φ ≫ Y.fromSpecStalk y := by
    rw [show a = _ from rfl, Category.assoc, w, ← Category.assoc]
    rw [show k = _ from rfl, ← Spec.map_comp]
    rfl
  have : IsLocalHom φ.hom := by
    apply (isLocalHom_iff_comap_closedPoint _).mpr
    apply (Y.fromSpecStalk y).isEmbedding.injective
    change (Spec.map φ ≫ Y.fromSpecStalk y) (closedPoint A) = _
    rw [← comm, Scheme.fromSpecStalk_closedPoint]
    change g (j (k (closedPoint A))) = _
    rw [atp, over]
  let F (x : X) : Prop := ∃ e : X.presheaf.stalk x ≃+* A,
    ((I.comap g).stalkIdeal x).map e.toRingHom = ((I.stalkIdeal y).map u).map v
  change F (j p)
  rw [← atp]
  change F (a (closedPoint A))
  have bij := flat_stalk_bijective a (closedPoint A)
  have eb : Function.Bijective (Scheme.stalkClosedPointTo a).hom :=
    (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso (.of A)).hom).comp bij
  refine ⟨RingEquiv.ofBijective _ eb, ?_⟩
  rw [Ideal.map_map]
  exact local_ideal a g y φ comm I

variable {X Y : Scheme.{u}} {g : X ⟶ Y} {y : Y} {x : Y.presheaf.stalk y}

/-- The ring and total transform at an actual point coincide with the
localization and extended ideal used in the local principalization tree. -/
theorem LocalChart.compare (c : LocalChart g y x) (p : PrimeSpectrum (Chart x))
    (over : g (c.j p) = y) (I : Y.IdealSheafData) :
    let A := Localization.AtPrime p.asIdeal
    ∃ e : X.presheaf.stalk (c.j p) ≃+* A,
      ((I.comap g).stalkIdeal (c.j p)).map e.toRingHom =
        ((I.stalkIdeal y).map (algebraMap (Y.presheaf.stalk y) (Chart x))).map
          (algebraMap (Chart x) A) :=
  local_compare c.j g y _ c.over p over I

end Surfaces.Eff.QuadraticTransform
