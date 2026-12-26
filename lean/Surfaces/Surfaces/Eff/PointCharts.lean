/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.StalkBound
public import TauCeti.AlgebraicGeometry.Blowup.AffineCharts

/-! # Two flat local charts above a closed point -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

universe u

variable {X Y : Scheme.{u}}

open reesAlgebra in
theorem local_square (I : Y.IdealSheafData) (y : Y) :
    ∃ a, IsPullback a (Proj.toSpecCoeff (grade (I.stalkIdeal y))) I.blowupToBase
      (Y.fromSpecStalk y) := by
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
  rw [I.stalkIdeal_eq_map ⟨U, aff⟩ y m]
  exact ⟨_, h⟩

variable (g : X ⟶ Y) (y : Y)

/-- A standard affine chart after base change to the local ring. -/
structure LocalChart (x : Y.presheaf.stalk y) where
  j : Spec (.of (Chart x)) ⟶ X
  [flat : Flat j]
  [imm : IsPreimmersion j]
  over : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) (Chart x))) ≫
    Y.fromSpecStalk y

attribute [instance] LocalChart.flat LocalChart.imm

variable {g y}

theorem point_charts (y : Y) (cl : IsClosed {y})
    {x z : Y.presheaf.stalk y} (gen : maximalIdeal (Y.presheaf.stalk y) = Ideal.span {x, z}) :
    let g := (Y.fromSpecResidueField y).ker.blowupToBase
    ∃ (c : LocalChart g y x) (d : LocalChart g y z),
      ∀ w, g w = y → w ∈ Set.range c.j ∪ Set.range d.j := by
  intro g
  have sq := local_square (Y.fromSpecResidueField y).ker y
  rw [PointBlowup.center_stalk y cl] at sq
  obtain ⟨a, ha⟩ := sq
  have := stalk_flat Y y
  have : Flat a := MorphismProperty.of_isPullback ha.flip inferInstance
  have : IsPreimmersion a := MorphismProperty.of_isPullback ha.flip inferInstance
  let s : Bool → Y.presheaf.stalk y := fun b ↦ if b then x else z
  have hs : Ideal.span (Set.range s) = maximalIdeal (Y.presheaf.stalk y) := by
    rw [gen]
    congr 1
    ext r
    simp [s, eq_comm, or_comm]
  let j := fun b ↦ affineBlowupι (Localization.Away (s b))
    (hs ▸ Ideal.subset_span ⟨b, rfl⟩ : s b ∈ maximalIdeal (Y.presheaf.stalk y))
  let c (b : Bool) : LocalChart g y (s b) :=
    { j := j b ≫ a
      over := by
        unfold g
        rw [Category.assoc, ha.w, ← Category.assoc, toSpecCoeff_reesAlgebra,
          affineBlowupι_toSpecZero] }
  refine ⟨c true, c false, fun w hw ↦ ?_⟩
  have m : w ∈ Set.range a := by
    rw [Scheme.Pullback.range_fst_of_isPullback ha, Set.mem_preimage]
    change g w ∈ _
    rw [hw]
    exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  obtain ⟨v, rfl⟩ := m
  have mem : v ∈ ⨆ i, (j i).opensRange := by
    rw [show (⨆ i, (j i).opensRange) = ⊤ from iSup_opensRange_affineBlowupι hs]
    trivial
  obtain ⟨i, p, rfl⟩ := TopologicalSpace.Opens.mem_iSup.mp mem
  cases i
  · exact Or.inr ⟨p, rfl⟩
  · exact Or.inl ⟨p, rfl⟩

end Surfaces.Eff.QuadraticTransform
