/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LeadingPower
public import Surfaces.Eff.JacobianTransform

/-! # The local rings of a retracted divisor

A retraction splits the map to the residue field of the generic
point of the divisor. Both maps respect the subrings of elements
regular at a specified point of the divisor.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

noncomputable section

namespace Retraction

variable {T S : Scheme.{u}} (i : T ⟶ S) (r : S ⟶ T) (h : i ≫ r = 𝟙 T)

include h in
theorem point (x : T) : r (i x) = x :=
  congrArg (fun f : T ⟶ T ↦ f x) h

def lift (h : i ≫ r = 𝟙 T) (x : T) : T.presheaf.stalk x ⟶ S.presheaf.stalk (i x) :=
  T.presheaf.stalkSpecializes (specializes_of_eq (point i r h x)) ≫ r.stalkMap (i x)

theorem split (x : T) : lift i r h x ≫ i.stalkMap x = 𝟙 _ := by
  rw [lift, Category.assoc, ← Scheme.Hom.stalkMap_comp]
  suffices ∀ (f : T ⟶ T) (a : f = 𝟙 T),
      T.presheaf.stalkSpecializes (specializes_of_eq
        (show f x = x from congrArg (fun g : T ⟶ T ↦ g x) a)) ≫ f.stalkMap x = 𝟙 _ from
    this _ h
  rintro _ rfl
  rw [Scheme.Hom.stalkMap_id]
  exact (Category.comp_id (T.presheaf.stalkSpecializes (specializes_refl x))).trans
    (T.presheaf.stalkSpecializes_refl x)

theorem natural {x y : T} (e : x ⤳ y) :
    T.presheaf.stalkSpecializes e ≫ lift i r h x =
      lift i r h y ≫ S.presheaf.stalkSpecializes (e.map i.continuous) := by
  rw [lift, lift, Category.assoc, ← Scheme.Hom.stalkSpecializes_stalkMap,
    ← Category.assoc, ← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp,
    TopCat.Presheaf.stalkSpecializes_comp]

variable [IsIntegral T]

abbrev ring := S.presheaf.stalk (i (genericPoint T))

abbrev residue : ring i →+* T.functionField := (i.stalkMap (genericPoint T)).hom

abbrev sectionMap (h : i ≫ r = 𝟙 T) : T.functionField →+* ring i :=
  (lift i r h (genericPoint T)).hom

abbrev near (x : T) : Subring (ring i) :=
  (S.presheaf.stalkSpecializes ((genericPoint_specializes x).map i.continuous)).hom.range

abbrev curveRing (x : T) : Subring T.functionField :=
  (algebraMap (T.presheaf.stalk x) T.functionField).range

theorem residue_section (z : T.functionField) : residue i (sectionMap i r h z) = z :=
  ConcreteCategory.congr_hom (split i r h (genericPoint T)) z

theorem section_regular (x : T) (z : T.functionField) (hz : z ∈ curveRing x) :
    sectionMap i r h z ∈ near i x := by
  obtain ⟨a, rfl⟩ := hz
  exact ⟨(lift i r h x).hom a,
    ConcreteCategory.congr_hom (natural i r h (genericPoint_specializes x)).symm a⟩

theorem residue_regular (x : T) (z : ring i) (hz : z ∈ near i x) :
    residue i z ∈ curveRing x := by
  obtain ⟨a, rfl⟩ := hz
  exact ⟨(i.stalkMap x).hom a,
    ConcreteCategory.congr_hom (i.stalkSpecializes_stalkMap _ _
      (genericPoint_specializes x)).symm a⟩

variable [IsIntegral S]

abbrev fieldMap : ring i →+* S.functionField := algebraMap _ _

theorem fieldMap_injective : Function.Injective (fieldMap i) :=
  IsFractionRing.injective _ _

theorem near_iff (x : T) (z : ring i) : z ∈ near i x ↔
    fieldMap i z ∈ (algebraMap (S.presheaf.stalk (i x)) S.functionField).range := by
  have e := (genericPoint_specializes x).map i.continuous
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (Scheme.algebraMap_stalkSpecializes e a).symm⟩
  rintro ⟨a, eq⟩
  exact ⟨a, fieldMap_injective i ((Scheme.algebraMap_stalkSpecializes e a).trans eq)⟩

end Retraction

end

end Surfaces.Eff
