/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryProjection
public import Surfaces.Eff.ProjAmple
public import Surfaces.Red.Models.Projective.ProjectiveImage
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine

/-! # A finite flat surjection to the projective line
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial CategoryTheory.Limits

noncomputable section

namespace Binary

variable {k : Type u} [Field k] (D : Binary k) (i : Fin 2)
open TauCeti.AlgebraicGeometry.projectiveLine

instance free : Module.Free k[X] (D.Chart i) :=
  Module.Free.of_basis (RootAlgebra.basis D.r (D.branch i) D.pos)

instance moduleFinite : Module.Finite k[X] (D.Chart i) :=
  Module.Finite.of_basis (RootAlgebra.basis D.r (D.branch i) D.pos)

instance chartNontrivial : Nontrivial (D.Chart i) := by
  have : Nonempty (Fin D.r) := ⟨⟨0, D.pos⟩⟩
  exact (RootAlgebra.basis D.r (D.branch i) D.pos).repr.toEquiv.nontrivial

instance baseFinite : IsFinite (D.baseMap i) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

instance baseFlat : Flat (D.baseMap i) :=
  (HasRingHomProperty.Spec_iff (P := @Flat)
    (φ := CommRingCat.ofHom (algebraMap k[X] (D.Chart i)))).mpr
      (RingHom.flat_algebraMap_iff.mpr inferInstance)

instance baseSurjective : Surjective (D.baseMap i) :=
  ⟨Algebra.IsIntegral.comap_surjective k[X] (D.Chart i)⟩

@[expose, implicit_reducible] def lineCover (k : Type u) [Field k] :
    (projectiveLine k).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 2) (fun _ ↦ Spec (.of k[X])) (polynomialChartι k)
    (fun x ↦ by
      have m : x ∈ Set.range (polynomialChartι k 0) ∪ Set.range (polynomialChartι k 1) := by
        rw [range_polynomialChartι_union_range_polynomialChartι]; trivial
      exact m.elim (fun a ↦ ⟨0, a⟩) fun a ↦ ⟨1, a⟩)

theorem local_projection (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (h : ∀ i, P (D.baseMap i)) : P D.projection := by
  apply IsZariskiLocalAtTarget.of_openCover (lineCover k)
  intro i
  change P (Limits.pullback.snd D.projection (polynomialChartι k i))
  rw [← P.cancel_left_of_respectsIso (D.square i).isoPullback.hom,
    (D.square i).isoPullback_hom_snd]
  exact h i

instance finite : IsFinite D.projection := D.local_projection _ (fun _ ↦ inferInstance)
instance flat : Flat D.projection := by
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat (Q := RingHom.Flat)
  exact D.local_projection _ (fun _ ↦ inferInstance)
instance surjective : Surjective D.projection := D.local_projection _ (fun _ ↦ inferInstance)

instance proper : IsProper (D.curve ↘ Spec (.of k)) :=
  inferInstanceAs (IsProper (D.projection ≫ (projectiveLine k ↘ Spec (.of k))))

theorem dimension : topologicalKrullDim D.curve = 1 := by
  rw [D.projection.topologicalKrullDim_eq_of_isClosedMap_of_surjective D.projection.isClosedMap,
    Scheme.IsCurveOver.topologicalKrullDim_eq_one k]

theorem ample : ∃ L : LineBundleClass D.curve, L.IsAmple := by
  have := QuasiCompact.compactSpace_of_compactSpace (projectiveLine k ↘ Spec (.of k))
  obtain ⟨L, h⟩ := ample_of_proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k))
    (Iso.refl (projectiveLine k))
  exact ⟨_, LinearSystem.ample_inverse D.projection h⟩

end Binary

end

end Surfaces.Eff
