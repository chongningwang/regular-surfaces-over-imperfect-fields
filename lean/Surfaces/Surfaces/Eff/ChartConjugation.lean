/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SplitDuality

/-! # The coordinate change attached to a torsor translation

After moving the marked section by s, the lift of translation by s
in these two charts is conjugation.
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
  [GrpObj H] {d : PointAction H Y} {K : InvertibleSheaf Y.left} {L : InvertibleSheaf X.left}

variable (h : FiniteTorsor d q) (M : HopfModel H) (I : BiIntegral k M.A)
  {ρ : FrameAction d K} (D : SplitDuality q L ρ I.form)

namespace HopfModel

/-- Express an arbitrary point of the group in Hopf coordinates. -/
@[expose] noncomputable def point (s : T ⟶ H) : T ⟶ SpecOver k M.A :=
  s ≫ M.iso.inv.hom.hom

theorem point_map (s : T ⟶ H) : M.point s ≫ M.iso.hom.hom.hom = s := by
  let i : SpecOver k M.A ≅ H := (Grp.forget _).mapIso M.iso
  change (s ≫ i.inv) ≫ i.hom = s
  rw [Category.assoc, i.inv_hom_id, Category.comp_id]

end HopfModel

namespace FiniteTorsor

theorem conjugation (s : T ⟶ H) (x : T ⟶ Y) (a : W ⟶ T) (g : W ⟶ SpecOver k M.A) :
    d.act (a ≫ s) ((h.chart M x).send a g) =
      (h.chart M (d.act s x)).send a ((a ≫ M.point s) * g * (a ≫ M.point s)⁻¹) := by
  simp only [chart, d.natural, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc,
    M.point_map, ← d.mul, mul_assoc, inv_mul_cancel, mul_one]

theorem compare (s : T ⟶ H) (x : T ⟶ Y) {w : T.left ⟶ X.left}
    (hx : x.left ≫ q.left = w) (ha : (d.act s x).left ≫ q.left = w)
    (b : LineFrame K (d.act s x).left) :
    D.frame (h.chart M x) hx (ρ.pull s x rfl b) =
      D.frame (h.chart M (d.act s x)) ha b := by
  refine D.change s _ _ _ (I.conjugation (M.point s)) ?_ (h.conjugation M s x) rfl hx ha b
  rw [mul_one, mul_inv_cancel]

end FiniteTorsor

end Surfaces.Eff
