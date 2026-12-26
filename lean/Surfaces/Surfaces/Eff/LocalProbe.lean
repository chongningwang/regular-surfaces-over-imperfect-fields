/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Mu

public import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-! # Detecting a finite kernel on points with values in local rings -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj


open Limits

namespace LocalProbe

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}

/-- An ideal that vanishes in every local ring vanishes on the scheme. -/
private theorem vanishes (I : X.left.IdealSheafData)
    (h : ∀ {R : Type u} [CommRing R] [IsLocalRing R] [Algebra k R]
      (a : SpecOver k R ⟶ X), I ≤ a.left.ker) : I = ⊥ := by
  apply eq_bot_iff.mpr
  intro U s hs
  change s ∈ (⊥ : Ideal _)
  rw [Ideal.mem_bot]
  apply TopCat.Presheaf.section_ext X.left.sheaf U.val
  intro x hx
  let f := X.left.fromSpecStalk x
  let _ := (Spec.preimage (f ≫ X.hom)).hom.toAlgebra
  let a : SpecOver k (X.left.presheaf.stalk x) ⟶ X :=
    Over.homMk f (Spec.map_preimage (f ≫ X.hom)).symm
  have eq : f.app U.val s = f.app U.val 0 :=
    (RingHom.mem_ker.mp (f.ideal_ker_le U (h a U hs))).trans (map_zero _).symm
  let z := IsLocalRing.closedPoint (X.left.presheaf.stalk x)
  have e : f z = x := Scheme.fromSpecStalk_closedPoint
  have hz : f z ∈ U.val := e.symm ▸ hx
  have transport (y : X.left) (hy : y ∈ U.val) (ey : y = x) :
      X.left.presheaf.germ U.val y hy s = X.left.presheaf.germ U.val y hy 0 →
        X.left.presheaf.germ U.val x hx s = X.left.presheaf.germ U.val x hx 0 := by
    subst y
    exact id
  apply transport _ hz e
  have : IsIso (f.stalkMap z) := Scheme.isIso_stalkMap_fromSpecStalk _ _ _
  apply (ConcreteCategory.bijective_of_isIso (f.stalkMap z)).injective
  erw [f.germ_stalkMap_apply U.val z hz, f.germ_stalkMap_apply U.val z hz]
  exact congrArg _ eq

theorem ext [IsSeparated Y.hom] {f g : X ⟶ Y}
    (h : ∀ {R : Type u} [CommRing R] [IsLocalRing R] [Algebra k R]
      (a : SpecOver k R ⟶ X), a ≫ f = a ≫ g) : f = g := by
  have e : (equalizer.ι f g).left.ker = ⊥ := by
    apply vanishes (X := X)
    intro R _ _ _ a
    have w := Scheme.Hom.le_ker_comp (equalizer.lift a (h a)).left (equalizer.ι f g).left
    rwa [← Over.comp_left, equalizer.lift_ι] at w
  have : IsIso (equalizer.ι f g).left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr e
  apply Over.OverMorphism.ext
  rw [← cancel_epi (equalizer.ι f g).left, ← Over.comp_left, ← Over.comp_left,
    equalizer.condition]

theorem iso (f : X ⟶ Y) [IsFinite X.hom] [IsSeparated Y.hom]
    (h : ∀ {R : Type u} [CommRing R] [IsLocalRing R] [Algebra k R],
      Function.Bijective (fun a : SpecOver k R ⟶ X ↦ a ≫ f)) : IsIso f := by
  have : Mono f := by
    constructor
    intro T a b w
    apply ext
    intro R _ _ _ x
    exact (h (R := R)).1 (by simp only [Category.assoc, w])
  have : Mono f.left := inferInstanceAs (Mono ((Over.forget _).map f))
  have : IsFinite (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  have : IsClosedImmersion f.left :=
    (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨IsFinite.of_comp _ Y.hom, inferInstance⟩
  have : IsIso f.left := by
    apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    apply vanishes (X := Y)
    intro R _ _ _ y
    obtain ⟨x, rfl⟩ := (h (R := R)).2 y
    exact Scheme.Hom.le_ker_comp _ _
  have : IsIso ((Over.forget _).map f) := this
  exact isIso_of_reflects_iso f (Over.forget _)

end LocalProbe

end Surfaces.Eff
