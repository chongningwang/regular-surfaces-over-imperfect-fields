/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PointDifference

/-! # The marked affine point and the point at infinity on the cusp
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

noncomputable section

namespace Binary

variable {k : Type u} [Field k]

section

variable (D : Binary k) (i : Fin 2) (f : D.Chart i →ₐ[k] k)

@[expose] def sectionOf : Spec (.of k) ⟶ D.curve :=
  Spec.map (CommRingCat.ofHom f.toRingHom) ≫ D.ι i

theorem section_over : D.sectionOf i f ≫ (D.curve ↘ Spec (.of k)) = 𝟙 _ := by
  rw [sectionOf, Category.assoc, D.ι_over, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ f.commutes a))

theorem outside (f : D.Chart 1 →ₐ[k] k) (hf : f (D.x 1) = 0) (p : Spec (.of k)) :
    D.sectionOf 1 f p ∉ Set.range (D.ι 0) := by
  let z := Spec.map (CommRingCat.ofHom f.toRingHom) p
  intro e
  have m : z ∈ Set.range (D.j 1) := by
    rw [Scheme.Pullback.range_fst_of_isPullback D.meet.flip]
    exact e
  apply (D.range_j 1 z).mp m
  change f (D.x 1) ∈ p.asIdeal
  rw [hf]
  exact Ideal.zero_mem _

end

variable (b : k)

@[expose] def infinityPoint : Spec (.of k) ⟶ (cusp b).curve :=
  (cusp b).sectionOf 1 ((cusp b).point 1 0 0 (by norm_num [infinity, cusp]))

theorem infinityPoint_over :
    infinityPoint b ≫ ((cusp b).curve ↘ Spec (.of k)) = 𝟙 _ :=
  (cusp b).section_over _ _

theorem cusp_class (h : (cusp b).Parameters) (s t : k) (p : t ^ 2 = s ^ 3 + b) :
    ∃ M : LineBundleClass (cusp b).curve, eulerDegree k M = 0 ∧ M ≠ 1 := by
  have := h.curve
  have := h.regular
  let f := (cusp b).point 0 s t (by simpa [cusp] using p)
  apply point_difference (show 0 < Scheme.genus k (cusp b).curve by
    rw [genus_one]; exact one_pos) ((cusp b).section_over 0 f) (infinityPoint_over b)
  intro eq
  have e : infinityPoint b (IsLocalRing.closedPoint k) ∈ Set.range ((cusp b).ι 0) :=
    eq ▸ ⟨_, rfl⟩
  exact (cusp b).outside _ (point_x ..) _ e

end Binary

end

end Surfaces.Eff
