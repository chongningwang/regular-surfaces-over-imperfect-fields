/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PreservesDual

/-! # Pointed trivializations of a finite family

With x a point of Y over T, a chart identifies Y ×[X] T with P × T.
The given point z of P corresponds to x. The universal bijections
include points over nonreduced schemes.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {P H T W X Y : Over (Spec (.of k))}
  {q : Y ⟶ X} {x : T ⟶ Y} {z : T ⟶ P}

/-- A Cartesian chart of q above the point x ≫ q, marked at x. -/
structure SplitChart (q : Y ⟶ X) (x : T ⟶ Y) (z : T ⟶ P) where
  send : ∀ {W}, (W ⟶ T) → (W ⟶ P) → (W ⟶ Y)
  natural : ∀ {W U} (b : U ⟶ W) (t : W ⟶ T) (g : W ⟶ P),
    b ≫ send t g = send (b ≫ t) (b ≫ g)
  marked : send (𝟙 T) z = x
  over : ∀ {W} (t : W ⟶ T) (g : W ⟶ P), send t g ≫ q = t ≫ x ≫ q
  complete : ∀ {W} (t : W ⟶ T) (y : W ⟶ Y), y ≫ q = t ≫ x ≫ q →
    ∃! g, send t g = y

@[expose] noncomputable def SplitChart.base (C : SplitChart q x z) (s : W ⟶ T) :
    SplitChart q (s ≫ x) (s ≫ z) where
  send t := C.send (t ≫ s)
  natural b t g := by rw [C.natural, Category.assoc]
  marked := by
    have m := C.natural s (𝟙 T) z
    simpa only [C.marked, Category.id_comp, Category.comp_id] using m.symm
  over t g := by rw [C.over, Category.assoc, Category.assoc]
  complete t y e := C.complete (t ≫ s) y (by simpa only [Category.assoc] using e)

variable [GrpObj H] {d : PointAction H Y}

/-- The trivialization in which the identity is carried to the chosen section. -/
@[expose] noncomputable def FiniteTorsor.chart (h : FiniteTorsor d q) (M : HopfModel H)
    (x : T ⟶ Y) : SplitChart q x (1 : T ⟶ SpecOver k M.A) where
  send t g := d.act (g ≫ M.iso.hom.hom.hom) (t ≫ x)
  natural b t g := by rw [d.natural, Category.assoc, Category.assoc]
  marked := by rw [Category.id_comp, MonObj.one_comp, d.one]
  over t g := by rw [h.invariant, Category.assoc]
  complete t y e := by
    let i : SpecOver k M.A ≅ H := (Grp.forget _).mapIso M.iso
    obtain ⟨s, hs, uniq⟩ := h.relation (t ≫ x) y (by rw [Category.assoc, e])
    refine ⟨s ≫ i.inv, ?_, fun g hg ↦ ?_⟩
    · change d.act (s ≫ i.inv ≫ i.hom) (t ≫ x) = y
      rw [i.inv_hom_id, Category.comp_id]
      exact hs
    · rw [← cancel_mono i.hom, Category.assoc, i.inv_hom_id, Category.comp_id]
      exact uniq _ hg

end Surfaces.Eff
