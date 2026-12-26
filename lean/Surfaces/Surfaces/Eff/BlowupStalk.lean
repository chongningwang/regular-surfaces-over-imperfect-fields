/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GeometricFiber
public import Surfaces.Eff.TwoGenerators
public import TauCeti.AlgebraicGeometry.Blowup.BaseChange
public import TauCeti.AlgebraicGeometry.Blowup.Restriction
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk

/-! # Localizing the blowup at a regular closed point of dimension two -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open IsLocalRing

namespace Surfaces.Eff.PointBlowup

universe u

variable {K : Type u} [Field K] {Y W : Scheme.{u}}

theorem parameters {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (dim : ringKrullDim R = 2) :
    ∃ s : Fin 2 → R, Ideal.span (Set.range s) = maximalIdeal R := by
  obtain ⟨S, card, gen⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal R).fg_of_isNoetherianRing
  have h : (maximalIdeal R).spanFinrank = 2 := by
    exact_mod_cast (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans dim
  let e := Fintype.equivFinOfCardEq (α := S) (by rw [Fintype.card_coe, card, h])
  refine ⟨fun i ↦ (e.symm i).val, ?_⟩
  rw [show Set.range (fun i ↦ (e.symm i).val) = (S : Set R) from
    (Set.range_comp (f := e.symm) (g := Subtype.val)).trans (by simp)]
  exact gen

private theorem point_stalk (i : Spec (.of K) ⟶ Y) [IsClosedImmersion i] :
    i.ker.stalkIdeal (i (closedPoint K)) =
      maximalIdeal (Y.presheaf.stalk (i (closedPoint K))) := by
  let x : Spec (.of K) := closedPoint K
  refine (i.ker_stalkMap_of_isClosedImmersion x).symm.trans ?_
  refine Eq.trans ?_ (maximalIdeal_comap (i.stalkMap x).hom)
  have field : IsField ((Spec (.of K)).presheaf.stalk x) :=
    (stalkClosedPointIso (.of K)).commRingCatIsoToRingEquiv.isField (Field.toIsField K)
  rw [isField_iff_maximalIdeal_eq.mp field]
  rfl

theorem center_stalk (y : Y) (cl : IsClosed {y}) :
    (Y.fromSpecResidueField y).ker.stalkIdeal y = maximalIdeal (Y.presheaf.stalk y) := by
  have := isClosed_singleton_iff_isClosedImmersion.mp cl
  have h := point_stalk (K := Y.residueField y) (Y.fromSpecResidueField y)
  exact Eq.mp (congrArg (fun z ↦ (Y.fromSpecResidueField y).ker.stalkIdeal z =
    maximalIdeal (Y.presheaf.stalk z))
    (Y.fromSpecResidueField_apply y (closedPoint (Y.residueField y)))) h

/-- Compute a field-valued fiber using the Rees algebra of the stalk ideal. -/
theorem local_embedding (I : Y.IdealSheafData) (p : Spec (.of K) ⟶ Y)
    {a : W ⟶ I.blowup} {b : W ⟶ Spec (.of K)} (sq : IsPullback a b I.blowupToBase p)
    (gen : ∃ s : Fin 2 → Y.presheaf.stalk (p (closedPoint K)),
      Ideal.span (Set.range s) = I.stalkIdeal (p (closedPoint K))) :
    ∃ i : W ⟶ projectiveLine K, IsClosedImmersion i ∧ i ≫ projectiveLine K ↘ Spec (.of K) = b := by
  let y := p (closedPoint K)
  obtain ⟨U, aff, m, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y)
    (TopologicalSpace.Opens.mem_top y)
  let _ := Y.presheaf.algebra_section_stalk (⟨y, m⟩ : U)
  have := aff.isLocalization_stalk ⟨y, m⟩
  have : Module.Flat Γ(Y, U) (Y.presheaf.stalk y) :=
    IsLocalization.flat _ (aff.primeIdealOf ⟨y, m⟩).asIdeal.primeCompl
  let J := I.ideal ⟨U, aff⟩
  have h := (isPullback_affineBlowup_of_flat J (Y.presheaf.stalk y)).paste_horiz
    (I.isPullback_blowupChart_fromSpec aff).flip
  have eq : Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) (Y.presheaf.stalk y))) ≫
      aff.fromSpec = Y.fromSpecStalk y := aff.fromSpecStalk_eq_fromSpecStalk m
  rw [eq] at h
  have t : IsPullback a b I.blowupToBase
      (Spec.map (Scheme.stalkClosedPointTo p) ≫ Y.fromSpecStalk y) := by
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact sq
  obtain ⟨s, hs⟩ := gen
  rw [I.stalkIdeal_eq_map ⟨U, aff⟩ y m] at hs
  obtain ⟨e, he, w⟩ := embedding hs
  exact embed_fiber (t.of_right' h) e w

end Surfaces.Eff.PointBlowup
