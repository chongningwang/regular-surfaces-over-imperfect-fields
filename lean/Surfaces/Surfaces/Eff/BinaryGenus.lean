/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartBoundary

/-! # The arithmetic genus of the binary cover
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

open Scheme.Modules OpenSections
open scoped MonoidalCategory

theorem two_charts : (D.ι 0).opensRange ⊔ (D.ι 1).opensRange = ⊤ := by
  exact SetLike.ext' D.ranges

theorem overlap_range : (D.j 0 ≫ D.ι 0).opensRange =
    (D.ι 0).opensRange ⊓ (D.ι 1).opensRange := by
  ext z
  change z ∈ Set.range ((D.j 0 ≫ D.ι 0)) ↔
    z ∈ Set.range (D.ι 0) ∧ z ∈ Set.range (D.ι 1)
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨⟨D.j 0 p, rfl⟩, ⟨D.j 1 p, ?_⟩⟩
    rw [D.glue.w]
    rfl
  · rintro ⟨⟨p, rfl⟩, h⟩
    obtain ⟨q, rfl⟩ : p ∈ Set.range (D.j 0) := by
      rw [Scheme.Pullback.range_fst_of_isPullback D.meet]
      exact h
    exact ⟨q, rfl⟩

theorem overlap_range_over : (D.j 0 ≫ D.ι 0) ≫ (D.curve ↘ Spec (.of k)) =
    Spec.map (CommRingCat.ofHom (algebraMap k D.Overlap)) := by
  rw [Category.assoc, D.ι_over, j, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (D.inc 0).commutes))

/-- The free Laurent coefficient at the gap gives the unique class in degree one. -/
theorem h1 : Module.finrank k (Cohomology (𝟙_ D.curve.Modules) 1) = 1 := by
  let j := D.j 0 ≫ D.ι 0
  refine D.cokernel (boundary j D.overlap_range D.two_charts D.overlap_range_over) ?_
    (OpenSections.surjective D.two_charts j D.overlap_range D.overlap_range_over
      (isAffineOpen_opensRange (D.ι 0)) (isAffineOpen_opensRange (D.ι 1)))
  intro x
  rw [criterion]
  have e (a : Γ(D.curve, (D.ι 0).opensRange)) (b : Γ(D.curve, (D.ι 1).opensRange)) :
      value j D.overlap_range (D.curve.presheaf.map (homOfLE inf_le_left).op a -
        D.curve.presheaf.map (homOfLE inf_le_right).op b) =
      D.inc 0 (value (D.ι 0) rfl a) - D.inc 1 (value (D.ι 1) rfl b) := by
    rw [map_sub, value_res (D.ι 0) rfl j D.overlap_range (D.inc 0).toRingHom rfl,
      value_res (D.ι 1) rfl j D.overlap_range (D.inc 1).toRingHom D.glue.w.symm]
    rfl
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨_, _, (e a b).symm.trans h⟩
  · rintro ⟨f, g, h⟩
    refine ⟨(value (D.ι 0) rfl).symm f, (value (D.ι 1) rfl).symm g, ?_⟩
    rw [e, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, h]

theorem h1_trivial :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial D.curve).obj 1) = 1 :=
  (finrank_cohomology_congr k (InvertibleSheaf.trivialObjIsoUnit D.curve) 1).trans D.h1

private theorem finite_of_one {V : Type u} [AddCommGroup V] [Module k V]
    (h : Module.finrank k V = 1) : FiniteDimensional k V :=
  Module.finite_of_finrank_pos (by rw [h]; exact one_pos)

instance finite_h1 :
    FiniteDimensional k (Cohomology (InvertibleSheaf.trivial D.curve).obj 1) :=
  finite_of_one D.h1_trivial

theorem genus_one : Scheme.genus k D.curve = 1 := by
  rw [Scheme.genus_def]
  exact D.h1_trivial

end Binary

end

end Surfaces.Eff
