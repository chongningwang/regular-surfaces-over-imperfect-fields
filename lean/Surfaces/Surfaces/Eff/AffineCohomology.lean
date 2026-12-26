/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Cover
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
public import TauCeti.AlgebraicGeometry.Modules.Unit

/-! # Cohomology over an affine base

An affine morphism into a projective surface over k, proper over an
affine k-scheme S, admits a finite map to a projective space over S.
Use it to prove finiteness over S and check stalk flatness for the
structure sheaf.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules TauCeti.SymmetricAlgebra Opposite
open scoped TensorProduct

variable {k R : Type u} [Field k] [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of R))]

theorem affine_lift {A B C D : Scheme.{u}} {p : A ⟶ B} {q : A ⟶ C}
    {f : B ⟶ D} {g : C ⟶ D} (sq : IsPullback p q f g) [IsSeparated g]
    {i : Y ⟶ B} [IsAffineHom i] {j : Y ⟶ C} (w : i ≫ f = j ≫ g) :
    IsAffineHom (sq.lift i j w) := by
  have : IsSeparated p := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsAffineHom (sq.lift i j w ≫ p) := by rw [sq.lift_fst]; infer_instance
  exact IsAffineHom.of_comp _ p

theorem finite_over_affine_of_projection [IsNoetherianRing R] [Algebra k R]
    {J : Type u} [Finite J]
    (proj : X ⟶ Coordinates.space k J) [proj.IsOver (Spec (.of k))] [IsFinite proj]
    [IsProper (Y ↘ Spec (.of R))]
    (i : Y ⟶ X) [IsAffineHom i]
    (w : i ≫ X ↘ Spec (.of k) = (Y ↘ Spec (.of R)) ≫ Spec.algebraMap k R)
    (M : Y.Modules) [M.IsFinitePresentation] (n : ℕ) :
    Module.Finite R (Cohomology M n) := by
  let := Fintype.ofFinite J
  let f := proj
  let V := J → k
  let P := Proj (homogeneousSubmodule R (R ⊗[k] V))
  have sq := Proj.isPullback_symmetricAlgebra_baseChange k R V
  have base : (i ≫ f) ≫ projToSpec k V = (Y ↘ Spec (.of R)) ≫ Spec.algebraMap k R := by
    rw [Category.assoc, ← over_eq_projToSpec, HomIsOver.comp_over]
    exact w
  let j : Y ⟶ P := sq.lift (i ≫ f) _ base
  have hj : j.IsOver (Spec (.of R)) := by
    constructor
    rw [over_eq_projToSpec]
    exact sq.lift_snd ..
  have aff : IsAffineHom j := affine_lift sq base
  have : IsProper (P ↘ Spec (.of R)) := by rw [over_eq_projToSpec]; infer_instance
  have : IsProper (j ≫ P ↘ Spec (.of R)) := by rw [HomIsOver.comp_over]; infer_instance
  have : IsFinite j :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨IsProper.of_comp j (P ↘ Spec (.of R)), aff⟩
  have : IsNoetherian P := isNoetherian_of_finiteType (P ↘ Spec (.of R))
  apply (j.moduleFinite_cohomology_pushforward_iff_of_isAffineHom R M n).mp
  exact finite_cohomology_of_isProjectiveOver R _ _

theorem finite_over_affine [IsNoetherianRing R] [Algebra k R]
    (h : RegularSurface k X) [IsProper (Y ↘ Spec (.of R))]
    (i : Y ⟶ X) [IsAffineHom i]
    (w : i ≫ X ↘ Spec (.of k) = (Y ↘ Spec (.of R)) ≫ Spec.algebraMap k R)
    (M : Y.Modules) [M.IsFinitePresentation] (n : ℕ) :
    Module.Finite R (Cohomology M n) := by
  obtain ⟨J, fin, proj, over, hf⟩ := Coordinates.finite_map h
  exact finite_over_affine_of_projection proj i w M n

attribute [local instance] Scheme.Modules.sectionsBaseModule in
theorem structure_stalk_flat (R : Type u) [CommRing R] {Z : Scheme.{u}}
    [Z.Over (Spec (.of R))] [Flat (Z ↘ Spec (.of R))] (x : Z) :
    Module.Flat R ((unit Z).presheaf.stalk x) := by
  obtain ⟨U, aff, hx, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : Z.Opens) from trivial)
  have hf : ((Z.baseRingToStructurePresheaf R).app (op U)).hom.Flat := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    have e := (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of R)).inv).mp
      inferInstance
    exact (RingHom.Flat.of_bijective (f := (Scheme.ΓSpecIso (.of R)).inv.hom) e).comp
      ((Z ↘ Spec (.of R)).flat_appLE (isAffineOpen_top _) aff le_top)
  have : Module.Flat R Γ(unit Z, U) := hf
  exact flat_stalk_of_flat_sections R (unit Z) aff ⟨x, hx⟩

end Surfaces.Eff
