/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NormalVanishingModel
public import Surfaces.Eff.BlowupModification
public import TauCeti.AlgebraicGeometry.IdealSheaf.Extension

/-! # Simultaneous principalization by a projective normal modification -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace Surfaces.Eff

universe u

variable {Y Z : Scheme.{u}} [IsIntegral Y]

theorem avoids_center (I : Y.IdealSheafData) (nz : I ≠ ⊥) :
    genericPoint Y ∉ I.support := by
  intro mem
  apply nz
  apply support_eq_top_iff.mp
  exact top_unique fun x _ ↦ (genericPoint_specializes x).mem_closed I.support.isClosed mem

theorem blowup_nonzero [IsNoetherian Y] (I : Y.IdealSheafData) (nz : I ≠ ⊥) :
    IsModification I.blowupToBase := by
  refine ⟨⟨I.support.compl, I.support.compl.isOpen.dense ⟨_, avoids_center I nz⟩, ?_,
    inferInstance⟩⟩
  rw [← I.compl_support_comap]
  have := I.isEffectiveCartier_comap_blowupToBase.isSchemeTheoreticallyDominant_support_compl_ι
  let V : I.blowup.Opens := (I.comap I.blowupToBase).support.compl
  have := isNoetherian_of_finiteType I.blowupToBase
  exact (show Set.range V.ι = (V : Set I.blowup) from V.range_ι) ▸ V.ι.denseRange

theorem cartier_further [IsIntegral Z] {I : Y.IdealSheafData} (nz : I ≠ ⊥)
    (f : Z ⟶ Y) [IsModification f] (eff : (I.comap f).IsEffectiveCartier)
    {D : Scheme.{u}} [IsIntegral D] (g : D ⟶ Z) [IsModification g] :
    (I.comap (g ≫ f)).IsEffectiveCartier := by
  rw [comap_comp]
  apply eff.comap_of_isIntegral
  change g (genericPoint D) ∈ (I.comap f).support.compl
  rw [I.compl_support_comap]
  change (g ≫ f) (genericPoint D) ∉ I.support
  rw [(g ≫ f).genericPoint_eq_of_isDominant]
  exact avoids_center I nz

theorem simultaneous_cartier {k : Type u} [Field k] (base : Y ⟶ Spec (.of k)) [IsProper base]
    {ι : Type*} (I : ι → Y.IdealSheafData) (nz : ∀ i, I i ≠ ⊥) (s : Finset ι) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z) (g : Z ⟶ Y),
      IsModification g ∧ HasAmpleLine Z ∧ ∀ i ∈ s, ((I i).comap g).IsEffectiveCartier := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨Z, a, b, g, m, amp⟩ := projective_normal_domination base
    exact ⟨Z, a, b, g, m, amp, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨Z, a, b, g, m, amp, pr⟩ := ih
    have := isNoetherian_of_finiteType (g ≫ base)
    let J := (I i).comap g
    have ne : J ≠ ⊥ := by
      have mem : genericPoint Z ∈ J.support.compl := by
        unfold J
        rw [(I i).compl_support_comap]
        change g (genericPoint Z) ∉ (I i).support
        rw [g.genericPoint_eq_of_isDominant]
        exact avoids_center _ (nz i)
      intro e
      rw [support_eq_top_iff.mpr e] at mem
      exact mem trivial
    have := blowup_nonzero J ne
    have := PointBlowup.reduced J
    have := (IsModification.birational J.blowupToBase).irreducibleSpace
    have := isIntegral_of_irreducibleSpace_of_isReduced J.blowup
    obtain ⟨D, d, n, q, h, ample⟩ :=
      projective_normal_domination (J.blowupToBase ≫ g ≫ base)
    refine ⟨D, d, n, (q ≫ J.blowupToBase) ≫ g, inferInstance, ample, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · rw [comap_comp]
      exact cartier_further ne J.blowupToBase J.isEffectiveCartier_comap_blowupToBase q
    exact cartier_further (nz j) g (pr j hjs) _

end Surfaces.Eff
