/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryOverlap
public import TauCeti.AlgebraicGeometry.Scheme.LocallyDirected
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-! # The two affine charts of a binary cover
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

abbrev affine := Spec (.of (D.Chart i))
abbrev intersection := Spec (.of D.Overlap)

@[expose] def j : D.intersection ⟶ D.affine i :=
  Spec.map (CommRingCat.ofHom (D.inc i).toRingHom)

instance j_open : IsOpenImmersion (D.j i) := by
  let _ := (D.inc i).toRingHom.toAlgebra
  have := D.localization i
  exact IsOpenImmersion.of_isLocalization (D.x i)

theorem range_j (z : D.affine i) : z ∈ Set.range (D.j i) ↔ D.x i ∉ z.asIdeal := by
  let _ := (D.inc i).toRingHom.toAlgebra
  have := D.localization i
  exact Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range D.Overlap (D.x i)) z

/-- The scheme obtained by gluing the two monic equations. -/
@[expose] def curve : Scheme.{u} := pushout (D.j 0) (D.j 1)

@[expose] def ι : D.affine i ⟶ D.curve :=
  if h : i = 0 then h.symm ▸ pushout.inl (D.j 0) (D.j 1)
  else (show i = 1 by omega).symm ▸ pushout.inr (D.j 0) (D.j 1)

instance ι_open : IsOpenImmersion (D.ι i) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact inferInstanceAs (IsOpenImmersion (pushout.inl (D.j 0) (D.j 1)))
  · exact inferInstanceAs (IsOpenImmersion (pushout.inr (D.j 0) (D.j 1)))

theorem glue : IsPushout (D.j 0) (D.j 1) (D.ι 0) (D.ι 1) :=
  IsPushout.of_hasPushout (D.j 0) (D.j 1)

theorem meet : IsPullback (D.j 0) (D.j 1) (D.ι 0) (D.ι 1) :=
  Scheme.isPullback_pushout_of_isOpenImmersion _ _

theorem condition : D.j i ≫ D.ι i = D.j i.rev ≫ D.ι i.rev := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact D.glue.w
  · exact D.glue.w.symm

theorem ranges : Set.range (D.ι 0) ∪ Set.range (D.ι 1) = Set.univ :=
  Scheme.range_pushout_inl_union_range_pushout_inr (D.j 0) (D.j 1)

theorem covered (x : D.curve) : ∃ i z, D.ι i z = x := by
  have m : x ∈ Set.range (D.ι 0) ∪ Set.range (D.ι 1) := by rw [D.ranges]; trivial
  exact m.elim (fun v ↦ ⟨0, v⟩) fun v ↦ ⟨1, v⟩

@[expose, implicit_reducible] def cover : D.curve.OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 2) D.affine D.ι D.covered

end Binary

end

end Surfaces.Eff
