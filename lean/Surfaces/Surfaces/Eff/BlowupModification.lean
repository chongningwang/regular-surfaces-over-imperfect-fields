/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupStalk
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-! # The blowup at a closed point of a surface is an integral modification -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Eff.PointBlowup

universe u

variable {Y : Scheme.{u}} [IsIntegral Y]

theorem reduced (I : Y.IdealSheafData) : IsReduced I.blowup := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  obtain ⟨U, hU, m, -⟩ := exists_isAffineOpen_mem_and_subset
    (show I.blowupToBase x ∈ ⊤ from trivial)
  have mem : x ∈ Set.range (I.blowupChart hU) := by
    rw [← Scheme.Hom.coe_opensRange, I.opensRange_blowupChart]
    exact m
  obtain ⟨z, hz⟩ := mem
  rw [← hz]
  have : Nonempty U := ⟨⟨_, m⟩⟩
  have : IsReduced (Proj (reesAlgebra.grade (I.ideal ⟨U, hU⟩))) := by infer_instance
  exact isReduced_of_injective _
    (asIso ((I.blowupChart hU).stalkMap z)).commRingCatIsoToRingEquiv.injective

theorem modification [IsNoetherian Y] (y : Y) (cl : IsClosed {y})
    (dim : ringKrullDim (Y.presheaf.stalk y) = 2) :
    IsModification (Y.fromSpecResidueField y).ker.blowupToBase := by
  let I := (Y.fromSpecResidueField y).ker
  have : (I.support : Set Y) = {y} := (Y.fromSpecResidueField y).support_ker.trans
    (by rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
  refine ⟨⟨I.support.compl, ?_, ?_, inferInstance⟩⟩
  · apply I.support.compl.isOpen.dense
    refine ⟨genericPoint Y, fun h ↦ ?_⟩
    have eq : genericPoint Y = y := (this ▸ h : genericPoint Y ∈ ({y} : Set Y))
    rw [ringKrullDim_stalk_eq_coheight, ← eq,
      Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint] at dim
    simp at dim
  rw [← I.compl_support_comap]
  have := I.isEffectiveCartier_comap_blowupToBase.isSchemeTheoreticallyDominant_support_compl_ι
  let V : I.blowup.Opens := (I.comap I.blowupToBase).support.compl
  have := isNoetherian_of_finiteType I.blowupToBase
  exact (show Set.range V.ι = (V : Set I.blowup) from V.range_ι) ▸ V.ι.denseRange

end Surfaces.Eff.PointBlowup
