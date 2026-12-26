/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupModification

/-! # The geometric fibers of a blowup at a regular closed point -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Surfaces.Red IsLocalRing

namespace Surfaces.Eff.PointBlowup

universe u

variable {k K : Type u} [Field k] [Field K] {Y Z W : Scheme.{u}}

/-- A fiber with more than one point must lie above the original center. -/
theorem over_center (I : Y.IdealSheafData) {t : Z ⟶ Y} {g : W ⟶ Z} {a : W ⟶ I.blowup}
    (sq : IsPullback a g I.blowupToBase t) (z : Z) (big : ¬ (g ⁻¹' {z}).Subsingleton) :
    t z ∈ I.support := by
  by_contra out
  let p := Z.fromSpecResidueField z
  let U : Y.Opens := I.support.compl
  have sub : Set.range (p ≫ t) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply, show p x = z from Z.fromSpecResidueField_apply z x]
    exact out
  have s := (IsPullback.of_hasPullback g p).paste_horiz sq
  rw [← IsOpenImmersion.lift_fac U.ι (p ≫ t) sub] at s
  have w := s.of_right' (isPullback_morphismRestrict I.blowupToBase U).flip
  have := w.isIso_snd_of_isIso
  have : Subsingleton (pullback g p : Scheme.{u}) :=
    (pullback.snd g p).homeomorph.injective.subsingleton
  apply big
  rw [← g.range_fiberι]
  exact Set.subsingleton_range (pullback.fst g p)

theorem generators_at (y : Y) (cl : IsClosed {y}) [IsRegularLocalRing (Y.presheaf.stalk y)]
    (dim : ringKrullDim (Y.presheaf.stalk y) = 2) (x : Y) (hx : x = y) :
    ∃ s : Fin 2 → Y.presheaf.stalk x, Ideal.span (Set.range s) =
      (Y.fromSpecResidueField y).ker.stalkIdeal x := by
  subst x
  rw [center_stalk y cl]
  exact parameters dim

/-- No separability or geometric regularity of the center is used. -/
theorem rational [IsAlgClosed K] [IsIntegral Y] [IsNormalScheme Y]
    {β : Y ⟶ Spec (.of k)} [LocallyOfFiniteType β] [IsNoetherian Y]
    (y : Y) (cl : IsClosed {y})
    [IsRegularLocalRing (Y.presheaf.stalk y)] (dim : ringKrullDim (Y.presheaf.stalk y) = 2)
    {t : Z ⟶ Y} {τ : Z ⟶ Spec (.of K)} {j : Spec (.of K) ⟶ Spec (.of k)}
    (base : IsPullback t τ β j) {g : W ⟶ Z} {a : W ⟶ (Y.fromSpecResidueField y).ker.blowup}
    (sq : IsPullback a g (Y.fromSpecResidueField y).ker.blowupToBase t) :
    RationalFibers τ g := by
  let I := (Y.fromSpecResidueField y).ker
  have := isClosed_singleton_iff_isClosedImmersion.mp cl
  have : LocallyOfFiniteType τ := MorphismProperty.of_isPullback base inferInstance
  have : Flat t := MorphismProperty.of_isPullback base.flip inferInstance
  have := modification y cl dim
  have := reduced I
  have := (IsModification.birational I.blowupToBase).irreducibleSpace
  have := isIntegral_of_irreducibleSpace_of_isReduced I.blowup
  have := Modification.contraction I.blowupToBase
  have := contraction sq
  refine ⟨inferInstance, inferInstance, fun z ↦ ?_⟩
  by_cases fin : (g ⁻¹' {z}).Finite
  · exact .inl (singleton_of_finite g z fin)
  have eq : t z = y := by
    have m := over_center I sq z (fun h ↦ fin h.finite)
    have h : (I.support : Set Y) = {y} :=
      (Y.fromSpecResidueField y).support_ker.trans (by
        rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
    exact (h ▸ m : t z ∈ ({y} : Set Y))
  have hz := closed_above base z (eq.symm ▸ cl)
  let p := pointOfClosedPoint τ z hz
  have ep (x : Spec (.of K)) : p x = z := pointOfClosedPoint_apply _ _ _ x
  have ran : Set.range p = {z} := by
    ext x
    exact ⟨by rintro ⟨w, rfl⟩; exact ep w,
      fun (h : x = z) ↦ ⟨closedPoint K, (ep _).trans h.symm⟩⟩
  have s := (IsPullback.of_hasPullback g p).paste_horiz sq
  obtain ⟨e, he, w⟩ := local_embedding I (p ≫ t) s
    (generators_at y cl dim _ ((congrArg t (ep (closedPoint K))).trans eq))
  exact .inr (line_of_infinite g τ z p (pointOfClosedPoint_comp _ _ _) ran fin e w)

end Surfaces.Eff.PointBlowup
