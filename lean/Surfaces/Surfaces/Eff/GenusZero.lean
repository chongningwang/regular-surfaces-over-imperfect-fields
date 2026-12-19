/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Geometric
public import Surfaces.Red.Models.ExceptionalCurves.FirstKind
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Geometric domination of an integral genus-zero curve

Normalize first to obtain a two-affine cover. After arbitrary algebraic
extension the cover still has two affine charts. Every closed subscheme
of dimension one inherits vanishing of H¹ of the structure sheaf. This
argument works when the geometric fiber is reducible or nonreduced.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open TauCeti Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData

variable {k K : Type u} [Field k] [Field K] {C W : Scheme.{u}}
  [C.Over (Spec (.of k))] [C.IsCurveOver k]

theorem genus_zero_normal (zero : Scheme.genus k C = 0) :
    ∃ (N : Scheme.{u}) (_ : N.Over (Spec (.of k))) (_ : N.IsCurveOver k) (_ : IsNormalScheme N)
      (a : N ⟶ C), Surjective a ∧ a ≫ C ↘ Spec (.of k) = N ↘ Spec (.of k) ∧
        Scheme.genus k N = 0 := by
  let N := (C.fromSpecStalk (genericPoint C)).normalization
  let a : N ⟶ C := (C.fromSpecStalk (genericPoint C)).fromNormalization
  let _ : N.Over (Spec (.of k)) := ⟨a ≫ C ↘ Spec (.of k)⟩
  have : a.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsFinite a :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (C ↘ Spec (.of k))
  have := Scheme.IsCurveOver.isNoetherian k C
  have : N.IsCurveOver k := Scheme.IsCurveOver.of_isModification k a
  have le := Scheme.genus_le_of_isModification k a
  exact ⟨N, inferInstance, inferInstance, inferInstance, a, inferInstance, rfl, by omega⟩

theorem genus_zero_line [IsAlgClosed k] (zero : Scheme.genus k C = 0) :
    ∃ g : (projectiveLine.toOver k).left ⟶ C, Surjective g ∧
      g ≫ C ↘ Spec (.of k) = (projectiveLine.toOver k).hom := by
  obtain ⟨N, over, curve, normal, a, surj, comm, gen⟩ := genus_zero_normal zero
  have := Scheme.IsCurveOver.isNoetherian k N
  have (t : CodimensionOnePoint N) : IsDiscreteValuationRing (N.presheaf.stalk (t : N)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨x, _, hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := N))
  rw [Scheme.genus_def] at gen
  obtain ⟨e, he⟩ := N.exists_iso_projectiveLine_of_genus_eq_zero_of_section gen
    (pointOfClosedPoint_comp (N ↘ Spec (.of k)) x hx)
  refine ⟨e.inv ≫ a, inferInstance, ?_⟩
  rw [Category.assoc, comm, ← he.comp_over, Iso.inv_hom_id_assoc]
  rfl

theorem subscheme_h1_zero [W.Over (Spec (.of K))] [IsProper (W ↘ Spec (.of K))]
    (cover : ∃ U V : W.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤)
    (zero : Subsingleton (Cohomology (InvertibleSheaf.trivial W).obj 1))
    (I : W.IdealSheafData) [I.subscheme.Over (Spec (.of K))]
    [I.subschemeι.IsOver (Spec (.of K))] :
    Subsingleton (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) := by
  have van := subsingleton_cohomology_of_two_le_of_isSeparated (R := K) cover I.sheaf 2 le_rfl
  have hz : Subsingleton (Cohomology (SheafOfModules.unit W.ringCatSheaf) 1) :=
    (trivialCohomologyBaseLinearEquiv K W 1).symm.toEquiv.subsingleton
  have : Subsingleton (Cohomology I.pushforwardSubscheme 1) :=
    subsingleton_cohomology_X₃ I.shortExact_toPushforwardSubscheme 1 2 rfl hz van
  have : Subsingleton (Cohomology (SheafOfModules.unit I.subscheme.ringCatSheaf) 1) :=
    (I.subschemeι.cohomologyPushforwardBaseLinearEquiv K _ 1).symm.toEquiv.subsingleton
  exact (trivialCohomologyBaseLinearEquiv K I.subscheme 1).toEquiv.subsingleton


/-- Even for inseparable extensions, one integral geometric component
dominates the original curve. -/
theorem genus_zero_component (K : Type u) [Field K] [Algebra k K] [Algebra.IsIntegral k K]
    [IsNormalScheme C] (zero : Scheme.genus k C = 0) :
    ∃ (T : Scheme.{u}) (_ : T.Over (Spec (.of K))) (_ : T.IsCurveOver K) (g : T ⟶ C),
      Surjective g ∧ g ≫ C ↘ Spec (.of k) = (T ↘ Spec (.of K)) ≫ Spec.algebraMap k K ∧
        Scheme.genus K T = 0 := by
  have := Scheme.IsCurveOver.isNoetherian k C
  have (t : CodimensionOnePoint C) : IsDiscreteValuationRing (C.presheaf.stalk (t : C)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  let W := Extend k K C
  let q := Extend.fst k K C
  let _ : W.Over (Spec (.of K)) := Extend.over k K C
  have sq : IsPullback q (W ↘ Spec (.of K)) (C ↘ Spec (.of k)) (Spec.algebraMap k K) :=
    Extend.square k K C
  have : IsProper (W ↘ Spec (.of K)) := MorphismProperty.of_isPullback sq inferInstance
  have : IsIntegralHom (Spec.algebraMap k K) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : IsIntegralHom q := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Surjective q := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨x, hx⟩ := q.surjective (genericPoint C)
  let I := vanishingIdeal (X := W) ⟨closure {x}, isClosed_closure⟩
  let T := I.subscheme
  let _ : T.Over (Spec (.of K)) := ⟨I.subschemeι ≫ W ↘ Spec (.of K)⟩
  have : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsProper (T ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (I.subschemeι ≫ W ↘ Spec (.of K)))
  let g := I.subschemeι ≫ q
  have dom : g (genericPoint T) = genericPoint C := by
    unfold g I T
    rw [Scheme.Hom.comp_apply, subschemeι_genericPoint_vanishingIdeal_closure_singleton]
    exact hx
  have surj : Function.Surjective g := fun y ↦
    (genericPoint_specializes y).mem_closed g.isClosedMap.isClosed_range ⟨_, dom⟩
  have dim : topologicalKrullDim T = 1 := by
    rw [← Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k]
    refine le_antisymm ?_ (g.isClosedMap.specializingMap.topologicalKrullDim_le_of_surjective surj)
    have eq : topologicalKrullDim W = topologicalKrullDim C :=
      topologicalKrullDim_pullback_Spec_map_of_field (L := K) _
    exact I.subschemeι.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans eq.le
  have : T.IsCurveOver K := ⟨dim⟩
  refine ⟨T, inferInstance, inferInstance, g, ⟨surj⟩, ?_, ?_⟩
  · rw [show g = _ from rfl, Category.assoc, sq.w, ← Category.assoc]
    rfl
  obtain ⟨U, V, hU, hV, hUV⟩ := C.exists_two_affine_opens (k := k)
  have cover : ∃ U V : W.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ :=
    ⟨_, _, hU.preimage q, hV.preimage q, by rw [← Scheme.Hom.preimage_sup, hUV,
      Scheme.Hom.preimage_top]⟩
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  have := finiteDimensional_cohomology_trivial_of_isPullback sq 1
  have hz := (finrank_cohomology_trivial_eq_of_isPullback sq 1).trans
    ((Scheme.genus_def k C).symm.trans zero)
  have := subscheme_h1_zero (K := K) cover (Module.finrank_zero_iff.mp hz) I
  rw [Scheme.genus_def]
  exact Module.finrank_zero_of_subsingleton


theorem genus_zero_dominated (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra.IsIntegral k K] (zero : Scheme.genus k C = 0) :
    ∃ g : (projectiveLine.toOver K).left ⟶ C, Surjective g ∧
      g ≫ C ↘ Spec (.of k) = (projectiveLine.toOver K).hom ≫ Spec.algebraMap k K := by
  obtain ⟨N, over, curve, normal, a, surj, comm, gen⟩ := genus_zero_normal zero
  obtain ⟨T, over', curve', b, surj', comm', gen'⟩ := genus_zero_component K gen
  obtain ⟨c, surj'', comm''⟩ := genus_zero_line gen'
  exact ⟨c ≫ b ≫ a, inferInstance, by
    rw [Category.assoc, Category.assoc, comm, comm', ← Category.assoc, comm'']⟩

end Surfaces.Eff
