/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AffineCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-! # Cohomology of the structure sheaf on scheme-theoretic fibers

Compare arbitrary field-valued fibers with those over the residue field.
This lets us apply semicontinuity on an affine chart.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

variable {B X Y : Scheme.{u}} {F : Type u} [Field F] [Y.Over (Spec (.of F))]

@[expose] noncomputable def fiberH (g : X ⟶ B) (n : ℕ) (x : B) : ℕ :=
  let _ := g.fiberOverSpecResidueField x
  Module.finrank (B.residueField x) (Cohomology (InvertibleSheaf.trivial (g.fiber x)).obj n)

theorem fiberH_eq {g : X ⟶ B} [IsProper g] {i : Y ⟶ X} {v : Spec (.of F) ⟶ B}
    (sq : IsPullback i (Y ↘ Spec (.of F)) g v) (x : B)
    (w : B.residueField x ⟶ .of F) (e : v = Spec.map w ≫ B.fromSpecResidueField x) (n : ℕ) :
    Module.finrank F (Cohomology (InvertibleSheaf.trivial Y).obj n) = fiberH g n x := by
  let _ := g.fiberOverSpecResidueField x
  have t : IsPullback (g.fiberι x) (g.fiber x ↘ Spec (B.residueField x)) g
      (B.fromSpecResidueField x) := IsPullback.of_hasPullback _ _
  have : IsProper (g.fiber x ↘ Spec (B.residueField x)) :=
    MorphismProperty.of_isPullback t inferInstance
  have : CompactSpace (g.fiber x) :=
    QuasiCompact.compactSpace_of_compactSpace (g.fiber x ↘ Spec (B.residueField x))
  have : QuasiSeparatedSpace (g.fiber x) :=
    quasiSeparatedSpace_of_quasiSeparated (g.fiber x ↘ Spec (B.residueField x))
  let _ : Algebra (B.residueField x) F := w.hom.toAlgebra
  rw [e] at sq
  exact finrank_cohomology_trivial_eq_of_isPullback (IsPullback.of_right' sq t) n

theorem pullback_unit_h (F : Type u) [Field F] {Z : Scheme.{u}} [Z.Over (Spec (.of F))]
    (i : Z ⟶ X) (n : ℕ) :
    Module.finrank F (Cohomology ((Scheme.Modules.pullback i).obj (unit X)) n) =
    Module.finrank F (Cohomology (InvertibleSheaf.trivial Z).obj n) :=
  finrank_cohomology_congr F
    ((Scheme.Modules.pullback i).mapIso (InvertibleSheaf.trivialObjIsoUnit X).symm ≪≫
      InvertibleSheaf.pullbackTrivialObjIso i) n

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} [Z.Over (Spec (.of R))]

theorem fiberH_chart {g : X ⟶ B} [IsProper g] {j : Spec (.of R) ⟶ B} {i : Z ⟶ X}
    (sq : IsPullback i (Z ↘ Spec (.of R)) g j)
    (x : PrimeSpectrum R) (n : ℕ) :
    Module.finrank x.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback
      (Limits.pullback.fst (Z ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R x.asIdeal.ResidueField))))).obj
      (unit Z)) n) = fiberH g n (j x) := by
  let K := x.asIdeal.ResidueField
  let f := Z ↘ Spec (.of R)
  let b := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let _ : (Limits.pullback f b).Over (Spec (.of K)) := ⟨Limits.pullback.snd f b⟩
  let u := (Scheme.Spec.residueFieldIso (.of R) x).hom
  have eq : b = Spec.map u ≫ (Spec (.of R)).fromSpecResidueField x := by
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) x, ← Category.assoc,
      ← Spec.map_comp]
    simp only [u, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
    rfl
  have e : b ≫ j = Spec.map (j.residueFieldMap x ≫ u) ≫ B.fromSpecResidueField (j x) := by
    rw [eq, Category.assoc, Spec.map_comp, Category.assoc,
      j.SpecMap_residueFieldMap_fromSpecResidueField x]
  exact (pullback_unit_h K (Limits.pullback.fst f b) n).trans
    (fiberH_eq ((IsPullback.of_hasPullback f b).paste_horiz sq) (j x) _ e n)

theorem fiberH_upper [IsNoetherianRing R] {g : X ⟶ B} [IsProper g] [Flat g]
    {j : Spec (.of R) ⟶ B} {i : Z ⟶ X} (sq : IsPullback i (Z ↘ Spec (.of R)) g j)
    (fin : ∀ n, Module.Finite R (Cohomology (unit Z) n)) (n : ℕ) :
    UpperSemicontinuous (fun x : PrimeSpectrum R ↦ fiberH g n (j x)) := by
  have : IsProper (Z ↘ Spec (.of R)) := MorphismProperty.of_isPullback sq inferInstance
  have : Flat (Z ↘ Spec (.of R)) := MorphismProperty.of_isPullback sq inferInstance
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (Z ↘ Spec (.of R))
  have : Z.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (Z ↘ Spec (.of R))]
    infer_instance
  have upper := upperSemicontinuous_finrank_cohomology_fiber (unit Z)
    (structure_stalk_flat R) fin n
  exact (congrArg UpperSemicontinuous (funext fun x ↦ fiberH_chart sq x n)).mp upper

end Surfaces.Eff
