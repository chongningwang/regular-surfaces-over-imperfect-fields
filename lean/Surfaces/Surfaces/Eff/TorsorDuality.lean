/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartConjugation

/-! # The invariant comparison on a torsor

Evaluate the local comparison at the universal section over Y.
Restriction to an arbitrary point is computed in its own marked
chart. The comparison therefore intertwines the two linearizations.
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

namespace FiniteTorsor

/-- The frame of the pullback obtained from a generator upstairs. -/
@[expose] noncomputable def inducedFrame (b : LineFrame K (𝟙 Y.left)) : LineFrame L q.left :=
  D.frame (h.chart M (𝟙 Y)) (Category.id_comp _) (b.atPoint (𝟙 Y))

theorem inducedFrame_res (b : LineFrame K (𝟙 Y.left)) (x : T ⟶ Y)
    {w : T.left ⟶ X.left} (hx : x.left ≫ q.left = w) :
    (h.inducedFrame M I D b).res x.left hx =
      D.frame (h.chart M x) hx (b.atPoint x) := by
  have r := D.restrict (h.chart M (𝟙 Y)) x (h.chart M x) (Category.comp_id x)
    (MonObj.comp_one x) (fun t g ↦ by simp only [chart, Category.comp_id])
    (Category.id_comp _) hx hx (b.atPoint (𝟙 Y))
  rw [LineFrame.atPoint_res b (𝟙 Y) x (Category.comp_id x)] at r
  exact r

theorem action_iff_weight (b : LineFrame K (𝟙 Y.left)) (χ : Γ(H.left, ⊤)ˣ) :
    FrameEigen ρ b χ ↔ FrameWeight d (h.inducedFrame M I D b) χ := by
  constructor
  · intro a T s x w ha hx
    rw [h.inducedFrame_res M I D b _ ha, h.inducedFrame_res M I D b _ hx,
      ← h.compare M I D s x hx ha, a, D.scale]
  · intro a T s x
    apply (D.frame (h.chart M x) rfl).injective
    rw [h.compare M I D s x rfl (h.left s x), D.scale,
      ← h.inducedFrame_res M I D b _ (h.left s x), ← h.inducedFrame_res M I D b _ rfl]
    exact a s x _ rfl

end FiniteTorsor

end Surfaces.Eff
