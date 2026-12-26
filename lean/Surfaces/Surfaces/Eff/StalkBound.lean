/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PrincipalTree
public import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
public import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! # Transporting colength bounds along local models -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

universe u

theorem Bound.map_bijective {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} {n : ℕ}
    (h : Bound I n) (f : R →+* S) (bij : Function.Bijective f) : Bound (I.map f) n := by
  obtain ⟨a, J, rfl, len⟩ := h
  let e := RingEquiv.ofBijective f bij
  let q := Ideal.quotientEquiv J (J.map f) e rfl
  have : RingHomSurjective f := ⟨bij.2⟩
  let g : (R ⧸ J) →ₛₗ[f] (S ⧸ J.map f) :=
    { q.toAddMonoidHom with
      map_smul' := by
        intro r x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        change q (Ideal.Quotient.mk J (r * x)) = Ideal.Quotient.mk (J.map f) (f r * f x)
        change Ideal.Quotient.mk _ (f (r * x)) = _
        rw [map_mul] }
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
  exact ⟨_, _, rfl, (g.length_eq_of_bijective q.bijective).ge.trans len⟩

theorem Bound.descend {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} {n : ℕ}
    {f : R →+* S} (bij : Function.Bijective f) (h : Bound (I.map f) n) : Bound I n := by
  let e := RingEquiv.ofBijective f bij
  have m := h.map_bijective e.symm.toRingHom e.symm.bijective
  rw [Ideal.map_map, show e.symm.toRingHom.comp f = RingHom.id R from
    RingHom.ext fun a ↦ e.symm_apply_apply a, Ideal.map_id] at m
  exact m

variable {X Y : Scheme.{u}}

theorem flat_stalk_bijective (f : X ⟶ Y) [Flat f] [IsPreimmersion f] (x : X) :
    Function.Bijective (f.stalkMap x).hom := by
  let := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    .of_flat_of_isLocalHom
  exact ⟨FaithfulSMul.algebraMap_injective _ _, f.stalkMap_surjective x⟩

theorem stalk_flat (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) :=
  Flat.of_stalkMap _ fun _ ↦ .of_bijective (ConcreteCategory.bijective_of_isIso _)

/-- The stalk of a pulled-back ideal can be tested on a flat local chart
which is a preimmersion, even when the chart is not open. -/
theorem local_ideal {A : CommRingCat.{u}} [IsLocalRing A] (j : Spec A ⟶ X)
    (g : X ⟶ Y) (y : Y) (φ : Y.presheaf.stalk y ⟶ A) [IsLocalHom φ.hom]
    (w : j ≫ g = Spec.map φ ≫ Y.fromSpecStalk y) (I : Y.IdealSheafData) :
    ((I.comap g).stalkIdeal (j (closedPoint A))).map (Scheme.stalkClosedPointTo j).hom =
      (I.stalkIdeal y).map φ.hom := by
  rw [Scheme.IdealSheafData.stalkIdeal_comap, Ideal.map_map]
  change (I.stalkIdeal ((j ≫ g) (closedPoint A))).map
    (g.stalkMap _ ≫ Scheme.stalkClosedPointTo j).hom = _
  let F (u : Spec A ⟶ Y) := (I.stalkIdeal (u (closedPoint A))).map (Scheme.stalkClosedPointTo u).hom
  rw [← Scheme.stalkClosedPointTo_comp]
  change F (j ≫ g) = _
  rw [w]
  dsimp only [F]
  obtain ⟨U, hu, m, -⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ ⊤ from trivial)
  have h : (Spec.map φ ≫ Y.fromSpecStalk y) (closedPoint A) ∈ U := by
    change Y.fromSpecStalk y (Spec.map φ (closedPoint A)) ∈ U
    rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
    exact m
  rw [I.stalkIdeal_eq_map ⟨U, hu⟩ _ h, I.stalkIdeal_eq_map ⟨U, hu⟩ y m, Ideal.map_map,
    Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk]

end Surfaces.Eff.QuadraticTransform
