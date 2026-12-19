/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.Exceptional
public import Surfaces.Red.Intersection.Image
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-! # Integral curves over an algebraic extension -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace Surfaces.Red

open RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) (K : Type u) [Field K] [Algebra k K] [Algebra.IsIntegral k K]

abbrev scalarExtension (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (K : Type u) [Field K] [Algebra k K] :=
  pullback (X ↘ Spec (.of k)) (Spec.algebraMap k K)

abbrev scalarProjection (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (K : Type u) [Field K] [Algebra k K] : scalarExtension k X K ⟶ X :=
  pullback.fst _ _

include h in
/-- Choose an integral curve over K dominating the specified prime. This
allows the full base change to be reducible or nonreduced. -/
theorem RegularSurface.geometric_curve {Z : Scheme.{u}} (π : Z ⟶ scalarExtension k X K)
    [IsFinite π] [Surjective π] (i : CodimensionOnePoint X) :
    let _ := curveOver k i
    ∃ (T : Scheme.{u}) (_ : T.Over (Spec (.of K))) (_ : T.IsCurveOver K)
      (g : T ⟶ (prime i).subscheme) (_ : IsAffineHom g),
      ∃ t : T ⟶ Z, g (genericPoint T) = genericPoint (prime i).subscheme ∧
        t ≫ π ≫ scalarProjection k X K = g ≫ (prime i).subschemeι := by
  let _ := curveOver k i
  have := h.prime_curve i
  let C := (prime i).subscheme
  let p := C ↘ Spec (.of k)
  let a := Spec.algebraMap k K
  have : IsIntegralHom a :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  let j := (prime i).subschemeι
  let u : pullback p a ⟶ scalarExtension k X K :=
    pullback.lift (pullback.fst p a ≫ j) (pullback.snd p a)
      (by rw [Category.assoc]; exact pullback.condition)
  let B := pullback u π
  let l := pullback.fst u π
  let q := l ≫ pullback.fst p a
  let b := l ≫ pullback.snd p a
  obtain ⟨x, hx⟩ := q.surjective (genericPoint C)
  let I := vanishingIdeal (X := B) ⟨closure {x}, isClosed_closure⟩
  let T := I.subscheme
  let _ : T.Over (Spec (.of K)) := ⟨I.subschemeι ≫ b⟩
  have : IsProper (T ↘ Spec (.of K)) := inferInstanceAs (IsProper (I.subschemeι ≫ b))
  let g := I.subschemeι ≫ q
  have dom : g (genericPoint T) = genericPoint C := by
    unfold g I T
    rw [Scheme.Hom.comp_apply, subschemeι_genericPoint_vanishingIdeal_closure_singleton]
    exact hx
  have bound : topologicalKrullDim T ≤ 1 := by
    have eq : topologicalKrullDim (pullback p a : Scheme) = 1 :=
      (topologicalKrullDim_pullback_Spec_map_of_field (L := K) p).trans (h.curveDim i)
    exact I.subschemeι.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans
      (l.topologicalKrullDim_le.trans eq.le)
  have dim : topologicalKrullDim T = 1 := by
    have ht : topologicalKrullDim T = ↑(Order.height x) := by
      rw [← topologicalKrullDim_range_of_isPreimmersion I.subschemeι, range_subschemeι,
        coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk,
        TauCeti.height_eq_topologicalKrullDim_closure_singleton]
    refine le_antisymm bound ?_
    rw [ht]
    change (↑(1 : ℕ∞) : WithBot ℕ∞) ≤ _
    apply WithBot.coe_le_coe.mpr
    by_contra! small
    have zero : topologicalKrullDim T = 0 := by rw [ht, Order.lt_one_iff.mp small]; rfl
    have sub := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp zero
    have cl : IsClosed {genericPoint C} := by
      rw [← dom]
      simpa using g.isClosedMap _ (isClosed_singleton (x := genericPoint T))
    apply h.prime_not_closed i
    have push := (prime i).subschemeι.isClosedMap _ cl
    rw [Set.image_singleton, subschemeι_genericPoint_vanishingIdeal_closure_singleton] at push
    exact push
  have : T.IsCurveOver K := ⟨dim⟩
  refine ⟨T, inferInstance, inferInstance, g, inferInstance, I.subschemeι ≫ pullback.snd u π,
    dom, ?_⟩
  have fac : u ≫ scalarProjection k X K = pullback.fst p a ≫ j :=
    pullback.lift_fst _ _ _
  rw [Category.assoc, ← Category.assoc (pullback.snd u π), ← pullback.condition,
    Category.assoc, fac]
  simp only [g, q, l, j, Category.assoc]

end Surfaces.Red
