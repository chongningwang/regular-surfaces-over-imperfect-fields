/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.CoverField
public import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
public import TauCeti.AlgebraicGeometry.Normalization.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-! # Splitting the generic conic and extending a point over the normalized base -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Conic

universe u

variable {X C : Scheme.{u}} [IsIntegral C] (f : X ⟶ C)

/-- The generic fiber is a smooth geometrically integral curve of genus zero.
Properness will come from the surface. -/
@[expose] def Generic : Prop :=
  let F := pullback f (C.fromSpecStalk (genericPoint C))
  let π : F ⟶ Spec C.functionField := pullback.snd _ _
  let _ : F.Over (Spec (.of ↥C.functionField)) := ⟨π⟩
  SmoothOfRelativeDimension 1 π ∧ GeometricallyIrreducible π ∧
    Module.finrank C.functionField
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial F).obj 1) = 0

variable (L : Type u) [Field L] [Algebra C.functionField L]

/-- The point of the base with values in the splitting field. -/
abbrev point (C : Scheme.{u}) [IsIntegral C] (L : Type u) [Field L]
    [Algebra C.functionField L] : Spec (.of L) ⟶ C :=
  Spec.map (CommRingCat.ofHom (algebraMap C.functionField L)) ≫
    C.fromSpecStalk (genericPoint C)

/-- Splitting over the extension means an isomorphism over its spectrum. -/
@[expose] def Split : Prop :=
  let π := pullback.snd f (C.fromSpecStalk (genericPoint C))
  let i := Spec.map (CommRingCat.ofHom (algebraMap C.functionField L))
  ∃ e : pullback π i ≅ projectiveLine L,
    e.hom ≫ (projectiveLine L ↘ Spec (.of L)) = pullback.snd π i

variable {f} in
/-- A single residue field supplies both the splitting and the point to extend. -/
theorem Generic.split [IsProper f] (gen : Generic f) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra C.functionField E),
      FiniteDimensional C.functionField E ∧ Module.finrank C.functionField E ≤ 2 ∧
      Algebra.IsSeparable C.functionField E ∧ Split f E ∧
      ∃ a : Spec (.of E) ⟶ X, a ≫ f = point C E := by
  let j := C.fromSpecStalk (genericPoint C)
  let F := pullback f j
  let π : F ⟶ Spec C.functionField := pullback.snd _ _
  let _ : F.Over (Spec (.of ↥C.functionField)) := ⟨π⟩
  obtain ⟨sm, gi, zero⟩ := gen
  have : IsProper (F ↘ Spec (.of ↥C.functionField)) := inferInstanceAs (IsProper π)
  have : SmoothOfRelativeDimension 1 (F ↘ Spec (.of ↥C.functionField)) := sm
  have : GeometricallyIrreducible (F ↘ Spec (.of ↥C.functionField)) := gi
  have := SmoothOfRelativeDimension.smooth 1 (F ↘ Spec (.of ↥C.functionField))
  have := GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible
    (F ↘ Spec (.of ↥C.functionField))
  obtain ⟨x, fin, deg, sep⟩ :=
    F.exists_finrank_residueField_le_two_and_isSeparable_of_genus_eq_zero zero
  let E := ↥(F.residueField x)
  let i := Spec.map (CommRingCat.ofHom (algebraMap C.functionField E))
  let _ : (pullback π i).Over (Spec (.of E)) := ⟨pullback.snd _ _⟩
  obtain ⟨e, he⟩ := F.exists_iso_projectiveLine_of_isPullback_of_genus_eq_zero
    (Y := pullback π i) (K := E) (IsPullback.of_hasPullback π i) zero x (AlgHom.id _ _)
  refine ⟨E, inferInstance, inferInstance, fin, deg, sep, ⟨e, he.comp_over⟩,
    F.fromSpecResidueField x ≫ pullback.fst f j, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ j) (F.fromSpecResidueField_comp_over (k := ↥C.functionField) x)

/-- The normalization is a finite dominant normal curve of dimension one. -/
theorem cover (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsCurveOver k] (L : Type u) [Field L] [Algebra C.functionField L]
    [FiniteDimensional C.functionField L] :
    let p := point C L
    IsFinite p.fromNormalization ∧ IsDominant p.fromNormalization ∧
      IsNormalScheme p.normalization ∧ topologicalKrullDim p.normalization = 1 := by
  intro p
  have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap C.functionField L))) :=
    isDominant_iff_genericPoint_eq.mpr (Subsingleton.elim _ _)
  have : IsDominant p := by unfold p point; infer_instance
  have : IsFinite p.fromNormalization :=
    isFinite_fromNormalization_of_locallyOfFiniteType (C ↘ Spec (.of k)) L
  have : IsAffineHom p := by
    apply isAffineHom_of_forall_exists_isAffineOpen
    intro y
    obtain ⟨_, ⟨U, hu, rfl⟩, mem, -⟩ := C.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ y) isOpen_univ
    refine ⟨U, mem, hu, ?_⟩
    have η := (genericPoint_specializes y).mem_open U.isOpen mem
    have top : p ⁻¹ᵁ U = ⊤ := by
      unfold p point
      rw [Scheme.Hom.comp_preimage, Scheme.fromSpecStalk_preimage_eq_top η,
        Scheme.Hom.preimage_top]
    rw [top]
    exact isAffineOpen_top _
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rw [p.fromNormalization.topologicalKrullDim_eq_of_isClosedMap_of_surjective
    p.fromNormalization.isClosedMap, Scheme.IsCurveOver.topologicalKrullDim_eq_one k]

/-- Extend a point over the splitting field to the unique section with that
generic value, on any presentation of the cartesian square. -/
theorem extend (k : Type u) [Field k] {X C : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsCurveOver k] (f : X ⟶ C) [IsProper f] (L : Type u) [Field L]
    [Algebra C.functionField L] [FiniteDimensional C.functionField L]
    (a : Spec (.of L) ⟶ X) (ha : a ≫ f = point C L)
    {Y : Scheme.{u}} {φ : Y ⟶ X} {g : Y ⟶ (point C L).normalization}
    (sq : IsPullback φ g f (point C L).fromNormalization) :
    ∃! s : (point C L).normalization ⟶ Y, s ≫ g = 𝟙 _ ∧
      (point C L).toNormalization ≫ s ≫ φ = a := by
  let p := point C L
  obtain ⟨fin, dom, norm, dim⟩ := cover k (C := C) L
  have := isNoetherian_of_finiteType (p.fromNormalization ≫ C ↘ Spec (.of k))
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  obtain ⟨e, he⟩ := normalization_generic C L
  let z := sq.lift a p.toNormalization (ha.trans p.toNormalization_fromNormalization.symm)
  let x := e.inv ≫ z
  have hx : x ≫ g = p.normalization.fromSpecStalk (genericPoint p.normalization) := by
    unfold x
    rw [Category.assoc, Iso.inv_comp_eq, he]
    exact sq.lift_snd _ _ _
  obtain ⟨s, ⟨sec, val⟩, uniq⟩ := g.existsUnique_section_of_isNormalScheme dim.le x hx
  have eq : p.toNormalization ≫ s = z := by
    rw [← he, Category.assoc, val]
    exact e.hom_inv_id_assoc _
  refine ⟨s, ⟨sec, ?_⟩, ?_⟩
  · rw [← Category.assoc, eq]
    exact sq.lift_fst _ _ _
  · intro t ht
    apply uniq t
    refine ⟨ht.1, ?_⟩
    rw [show x = e.inv ≫ z from rfl, Iso.eq_inv_comp, ← Category.assoc, he]
    apply sq.hom_ext
    · rw [Category.assoc, ht.2]
      exact (sq.lift_fst _ _ _).symm
    · rw [Category.assoc, ht.1, Category.comp_id]
      exact (sq.lift_snd _ _ _).symm

end Surfaces.Red.Conic
