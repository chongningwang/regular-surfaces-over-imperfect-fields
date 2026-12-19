/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Height
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import Mathlib.RingTheory.Etale.Field

/-! # Scalar extension of a projective surface

Finite separable extensions preserve regularity. In characteristic zero the
surface is smooth, hence geometrically normal, even before imposing the degree
tests. Exact constants commute with flat field extension.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k K : Type u} [Field k] [Field K] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))]

theorem ProjectiveSurface.smooth [PerfectField k] (h : ProjectiveSurface k X) :
    Smooth (X ↘ Spec (.of k)) := by
  have := h.proper
  have := h.regular
  exact Scheme.Hom.smooth_of_isRegularLocalRing_stalk _

theorem ProjectiveSurface.geomNormal [PerfectField k] (h : ProjectiveSurface k X) :
    GeomNormal k X := by
  intro L _ y Z fst snd sq
  have : Smooth snd := MorphismProperty.of_isPullback sq h.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian snd
  have : TauCeti.AlgebraicGeometry.IsRegular Z := ⟨isRegularLocalRing_stalk_of_smooth snd⟩
  infer_instance

theorem GeomNormal.integral (n : GeomNormal k X) (h : RegularSurface k X) :
    GeometricallyIntegral (X ↘ Spec (.of k)) := by
  constructor
  intro L _ y Z fst snd sq
  have := n y fst snd sq
  have : IrreducibleSpace Z := h.irreducible.geometrically_irreducibleSpace y fst snd sq
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem exact_of_iso [Y.Over (Spec (.of k))]
    (iso : IsIso (Y ↘ Spec (.of k)).appTop) :
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections k Y) := by
  have eq : Scheme.Modules.baseRingToGlobalSections k Y =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (Y ↘ Spec (.of k)).appTop).hom :=
    RingHom.ext (Scheme.Modules.baseRingToGlobalSections_apply k Y)
  rw [eq]
  exact ConcreteCategory.bijective_of_isIso _

theorem iso_of_exact (h : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X)) :
    IsIso (X ↘ Spec (.of k)).appTop := by
  have eq : Scheme.Modules.baseRingToGlobalSections k X =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop).hom :=
    RingHom.ext (Scheme.Modules.baseRingToGlobalSections_apply k X)
  rw [eq] at h
  have : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h
  exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of k)).inv _

theorem etale_field (k K : Type u) [Field k] [Field K]
    [Algebra k K] [FiniteDimensional k K] [Algebra.IsSeparable k K] :
    Etale (Spec.algebraMap k K) := by
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr
    ⟨Algebra.FormallyEtale.of_isSeparable _ _, Algebra.FinitePresentation.of_finiteType.mp
      inferInstance⟩)

noncomputable section

variable (k K X) [Algebra k K]

abbrev Extend := pullback (X ↘ Spec (.of k)) (Spec.algebraMap k K)

namespace Extend

abbrev fst : Extend k K X ⟶ X := pullback.fst _ _

abbrev base : Extend k K X ⟶ Spec (.of K) := pullback.snd _ _

abbrev over : (Extend k K X).Over (Spec (.of K)) := ⟨base k K X⟩

theorem square : IsPullback (fst k K X) (base k K X)
    (X ↘ Spec (.of k)) (Spec.algebraMap k K) := IsPullback.of_hasPullback _ _

variable {k X} (h : RegularSurface k X)

include h

theorem proper : IsProper (base k K X) := MorphismProperty.of_isPullback (square k K X) h.proper

theorem irreducible : IrreducibleSpace (Extend k K X) :=
  pullback_of_geometrically h.irreducible.geometrically_irreducibleSpace K _

theorem dimension : topologicalKrullDim (Extend k K X) = 2 := by
  have := h.proper
  exact (topologicalKrullDim_pullback_Spec_map_of_field (L := K) _).trans h.dimension

theorem constants :
    let _ := over k K X
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections K (Extend k K X)) := by
  intro _
  have := h.proper
  have := iso_of_exact h.constants
  exact exact_of_iso (isIso_app_pullback_snd_of_flat _ _ (fun _ ↦
    Scheme.Hom.isIso_app_of_isIso_appTop _ _) ⊤)

theorem ample [Algebra.IsIntegral k K] : ∃ a : LineBundleClass (Extend k K X), a.IsAmple := by
  have : IsIntegralHom (Spec.algebraMap k K) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  obtain ⟨a, ha⟩ := h.ample
  exact ⟨_, LinearSystem.ample_inverse (fst k K X) ha⟩

theorem regular [Algebra.IsIntegral k K]
    (r : ∀ x : Extend k K X, IsRegularLocalRing ((Extend k K X).presheaf.stalk x)) :
    let _ := over k K X
    RegularSurface K (Extend k K X) := by
  intro _
  have := irreducible K h
  have := proper K h
  have := LocallyOfFiniteType.isLocallyNoetherian (base k K X)
  have : TauCeti.AlgebraicGeometry.IsRegular (Extend k K X) := ⟨r⟩
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced _, dimension K h, r, proper K h,
    ample K h, constants K h⟩

theorem etale [FiniteDimensional k K] [Algebra.IsSeparable k K] :
    let _ := over k K X
    RegularSurface K (Extend k K X) := by
  have := h.regularScheme
  have := h.regular
  have : Etale (fst k K X) := MorphismProperty.of_isPullback (square k K X).flip
    (etale_field k K)
  exact regular K h (isRegularLocalRing_stalk_of_smooth (fst k K X))

theorem perfect [Algebra.IsIntegral k K] [PerfectField k] :
    let _ := over k K X
    RegularSurface K (Extend k K X) := by
  have : Smooth (base k K X) := MorphismProperty.of_isPullback (square k K X) (projective h).smooth
  exact regular K h (isRegularLocalRing_stalk_of_smooth (base k K X))

end Extend

end

end Surfaces.Eff
