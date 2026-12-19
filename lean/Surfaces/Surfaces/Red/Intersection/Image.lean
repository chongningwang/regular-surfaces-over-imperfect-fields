/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.Modification
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-! # The image of a proper integral curve and its normalization -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.Curve

universe u

variable (k : Type u) [Field k] {C D : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]

/-- A nonconstant proper map out of a curve is finite, including over the generic point. -/
theorem finite_of_not_closed (f : C ⟶ D) [IsProper f]
    (nc : ¬ IsClosed {f (genericPoint C)}) : IsFinite f := by
  have := Scheme.IsCurveOver.isNoetherian k C
  have dim := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k).le
  suffices LocallyQuasiFinite f from IsFinite.of_isProper_of_locallyQuasiFinite f
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  by_cases e : y = f (genericPoint C)
  · subst y
    apply (Set.finite_singleton (genericPoint C)).subset
    intro x hx
    change f x = f (genericPoint C) at hx
    by_contra ne
    have cl := Scheme.isClosed_singleton_of_ne_genericPoint dim ne
    exact nc (by simpa [hx] using f.isClosedMap _ cl)
  by_cases m : y ∈ Set.range f
  swap
  · exact Set.finite_empty.subset fun x h ↦ (m ⟨x, h⟩).elim
  have ng : genericPoint C ∉ f ⁻¹' closure {y} := by
    intro h
    have a : y ⤳ f (genericPoint C) := specializes_iff_mem_closure.mpr h
    obtain ⟨x, rfl⟩ := m
    exact e (a.antisymm ((genericPoint_specializes x).map f.continuous)).eq
  exact (Scheme.finite_of_isClosed_of_genericPoint_notMem dim
    (isClosed_closure.preimage f.continuous) ng).subset (Set.preimage_mono subset_closure)

variable [D.Over (Spec (.of k))] [D.IsCurveOver k]

/-- Extend the map of generic points to the normalizations of two proper curves. -/
theorem lift_normal (f : C ⟶ D) [IsDominant f] [IsFinite f]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [IsIntegral Y] (a : X ⟶ C) (b : Y ⟶ D) [IsModification a] [IsModification b]
    [IsFinite a] [IsFinite b] (val : ∀ x : X, ValuationRing (X.presheaf.stalk x)) :
    ∃ g : X ⟶ Y, IsFinite g ∧ IsDominant g ∧ g ≫ b = a ≫ f := by
  have : IsIso b.functionFieldMap :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (Modification.bijective b)
  let u := inv b.functionFieldMap ≫ (a ≫ f).functionFieldMap
  let φ := Spec.map u ≫ Y.fromSpecStalk (genericPoint Y)
  let _ : X.Over D := ⟨a ≫ f⟩
  let _ : Y.Over D := ⟨b⟩
  have e : φ ≫ Y ↘ D = X.fromSpecStalk (genericPoint X) ≫ X ↘ D := by
    change (Spec.map u ≫ _) ≫ b = _ ≫ (a ≫ f)
    rw [Category.assoc, ← b.SpecMap_functionFieldMap_fromSpecStalk,
      ← (a ≫ f).SpecMap_functionFieldMap_fromSpecStalk, ← Category.assoc, ← Spec.map_comp]
    simp [u]
  have : IsFinite (Y ↘ D) := ‹IsFinite b›
  let g := Scheme.homOfFunctionField val φ e
  have comm : g ≫ b = a ≫ f := (Scheme.Hom.isOver_iff D).mp (inferInstance : g.IsOver D)
  have : IsFinite (g ≫ b) := by rw [comm]; infer_instance
  exact ⟨g, IsFinite.of_comp g b, g.isDominant_of_SpecMap_fromSpecStalk u
    (Scheme.fromSpecStalk_homOfFunctionField val φ e).symm, comm⟩

omit [C.IsCurveOver k] [D.IsCurveOver k] in
theorem same_degree [IsIntegral C] [IsIntegral D] (f : C ⟶ D) [IsDominant f]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (a : X ⟶ C) (b : Y ⟶ D)
    [IsModification a] [IsModification b] (g : X ⟶ Y) [IsDominant g] (comm : g ≫ b = a ≫ f) :
    Module.finrank g.functionFieldMap.hom.fieldRange X.functionField =
      Module.finrank f.functionFieldMap.hom.fieldRange C.functionField := by
  have eq (z : D.functionField) :
      g.functionFieldMap.hom (b.functionFieldMap.hom z) =
        a.functionFieldMap.hom (f.functionFieldMap.hom z) := by
    change (b.functionFieldMap ≫ g.functionFieldMap).hom z =
      (f.functionFieldMap ≫ a.functionFieldMap).hom z
    have cong (i j : X ⟶ D) [IsDominant i] [IsDominant j] (e : i = j) :
        i.functionFieldMap = j.functionFieldMap := by subst j; rfl
    rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp, cong _ _ comm]
  have top : a.functionFieldMap.hom.fieldRange = ⊤ :=
    top_unique fun x _ ↦ (Modification.bijective a).2 x
  have pre : g.functionFieldMap.hom.fieldRange.comap a.functionFieldMap.hom =
      f.functionFieldMap.hom.fieldRange := by
    ext x
    change (∃ z, g.functionFieldMap.hom z = a.functionFieldMap.hom x) ↔
      ∃ z, f.functionFieldMap.hom z = x
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨w, rfl⟩ := (Modification.bijective b).2 z
      exact ⟨w, (Modification.bijective a).1 ((eq w).symm.trans hz)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, eq z⟩
  rw [← pre, Subfield.finrank_comap, top, Subfield.relfinrank_top_right]

/-- Projection formula for finite dominant maps between possibly singular curves. -/
theorem degree (f : C ⟶ D) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]
    (L : LineBundleClass D) :
    eulerDegree k (pullback f L) =
      Module.finrank f.functionFieldMap.hom.fieldRange C.functionField * eulerDegree k L := by
  let X := (C.fromSpecStalk (genericPoint C)).normalization
  let Y := (D.fromSpecStalk (genericPoint D)).normalization
  let a : X ⟶ C := (C.fromSpecStalk (genericPoint C)).fromNormalization
  let b : Y ⟶ D := (D.fromSpecStalk (genericPoint D)).fromNormalization
  let _ : X.Over (Spec (.of k)) := ⟨a ≫ C ↘ Spec (.of k)⟩
  let _ : Y.Over (Spec (.of k)) := ⟨b ≫ D ↘ Spec (.of k)⟩
  have : a.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : b.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsFinite a :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (C ↘ Spec (.of k))
  have : IsFinite b :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (D ↘ Spec (.of k))
  have := Scheme.IsCurveOver.isNoetherian k C
  have := Scheme.IsCurveOver.isNoetherian k D
  have : IsRegular X := Scheme.IsCurveOver.isRegular_normalization k
  have : IsRegular Y := Scheme.IsCurveOver.isRegular_normalization k
  have : X.IsCurveOver k := Scheme.IsCurveOver.of_isModification k a
  have : Y.IsCurveOver k := Scheme.IsCurveOver.of_isModification k b
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsCurveOver.isNoetherian k Y
  have (t : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (t : X)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have (t : CodimensionOnePoint Y) : IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨g, fin, dom, comm⟩ := lift_normal k f a b (Scheme.IsCurveOver.valuationRing_stalk k X)
  have : g.IsOver (Spec (.of k)) := by
    constructor
    change g ≫ b ≫ D ↘ Spec (.of k) = a ≫ C ↘ Spec (.of k)
    rw [← Category.assoc, comm, Category.assoc, HomIsOver.comp_over]
  have : RelativeDimensionLE 1 (Y ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have := Scheme.IsCurveOver.valuationRing_stalk k Y
  rw [← Modification.degree k a, pullback_comp, ← comm, ← pullback_comp,
    eulerDegree_pullback_of_isDominant k g, Modification.degree k b, same_degree f a b g comm]

omit [D.IsCurveOver k] in
/-- A curve contributes zero if contracted. Otherwise the multiplicity of its
scheme-theoretic image is the degree of the extension of function fields. -/
theorem projection [IsProper (D ↘ Spec (.of k))] (f : C ⟶ D) [f.IsOver (Spec (.of k))] :
    (∀ L, intersectionNumber k f L = 0) ∨
    ∃ (T : Scheme.{u}) (_ : T.Over (Spec (.of k))) (_ : T.IsCurveOver k)
      (i : T ⟶ D) (_ : IsClosedImmersion i) (_ : i.IsOver (Spec (.of k)))
      (g : C ⟶ T) (_ : IsFinite g) (_ : IsDominant g), g ≫ i = f ∧
      ∀ L, intersectionNumber k f L =
        Module.finrank g.functionFieldMap.hom.fieldRange C.functionField *
          intersectionNumber k i L := by
  have : IsProper (f ≫ D ↘ Spec (.of k)) := by rw [HomIsOver.comp_over]; infer_instance
  have := IsProper.of_comp f (D ↘ Spec (.of k))
  have sur := f.toImage_surjective_of_isClosed_range f.isClosedMap.isClosed_range
  by_cases cl : IsClosed {f (genericPoint C)}
  · left
    intro L
    apply intersectionNumber_eq_zero_of_eq_comp k f f.toImage f.imageι f.toImage_imageι.symm
      (t := f.toImage (genericPoint C))
    intro y
    obtain ⟨x, rfl⟩ := sur y
    have e : f x = f (genericPoint C) :=
      ((genericPoint_specializes x).map f.continuous).mem_closed cl rfl
    have eq : f.toImage x = f.toImage (genericPoint C) := by
      apply f.imageι.isClosedEmbedding.injective
      simpa only [← Scheme.Hom.comp_apply, f.toImage_imageι] using e
    exact eq ▸ specializes_refl _
  right
  have := finite_of_not_closed k f cl
  have : IsFinite (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have := IsFinite.of_comp f.toImage f.imageι
  have : Surjective f.toImage := ⟨sur⟩
  let _ : f.image.Over (Spec (.of k)) := ⟨f.imageι ≫ D ↘ Spec (.of k)⟩
  have : f.imageι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : f.toImage.IsOver (Spec (.of k)) := by
    constructor
    change f.toImage ≫ f.imageι ≫ _ = _
    rw [← Category.assoc, f.toImage_imageι, HomIsOver.comp_over]
  have : f.image.IsCurveOver k := by
    have : IsProper (f.image ↘ Spec (.of k)) :=
      inferInstanceAs (IsProper (f.imageι ≫ D ↘ Spec (.of k)))
    constructor
    rw [← f.toImage.topologicalKrullDim_eq_of_isClosedMap_of_surjective f.toImage.isClosedMap]
    exact Scheme.IsCurveOver.topologicalKrullDim_eq_one k
  refine ⟨_, inferInstance, inferInstance, f.imageι, inferInstance, inferInstance,
    f.toImage, inferInstance, inferInstance, f.toImage_imageι, fun L ↦ ?_⟩
  simpa only [intersectionNumber_def, pullback_comp, f.toImage_imageι] using
    degree k f.toImage (pullback f.imageι L)

omit [D.IsCurveOver k] in
theorem pullback_zero [IsProper (D ↘ Spec (.of k))] (f : C ⟶ D) [f.IsOver (Spec (.of k))]
    {ω : InvertibleSheaf D} (zero : TestDegrees k D ω (· = 0)) :
    intersectionNumber k f (mk ω) = 0 := by
  rcases projection k f with contracted | ⟨T, over, curve, i, closed, base, g, fin, dom, _, eq⟩
  · exact contracted _
  have h := (testDegrees_iff_intersection k _ _).mp zero T i
    (Scheme.Hom.isOver_iff _ |>.mp base).symm (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
  rw [eq, h, mul_zero]

end Surfaces.Red.Curve
