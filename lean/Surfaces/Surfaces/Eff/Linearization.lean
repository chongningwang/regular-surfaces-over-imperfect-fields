/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SplitChart
public import Surfaces.Eff.DualizingAt

/-! # Linearizations on the sheaf of generators

All comparisons are at scheme-valued points and commute with restriction.
The direction of the action on frames is pullback.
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

namespace LineFrame

/-- Evaluate a global generator at a test point. -/
@[expose] noncomputable def atPoint (b : LineFrame K (𝟙 Y.left)) (x : T ⟶ Y) :
    LineFrame K x.left := b.res x.left (Category.comp_id _)

theorem atPoint_res (b : LineFrame K (𝟙 Y.left)) (x : T ⟶ Y) (s : W ⟶ T)
    {x' : W ⟶ Y} (h : s ≫ x = x') :
    (b.atPoint x).res s.left (congrArg Over.Hom.left h) = b.atPoint x' := by
  subst x'
  unfold atPoint
  rw [res_res]
  rfl

end LineFrame

/-- A linearization expressed on frames, with the unit and cocycle laws. -/
structure FrameAction (d : PointAction H Y) (K : InvertibleSheaf Y.left) where
  pull : ∀ {T} (s : T ⟶ H) (x : T ⟶ Y) {y : T ⟶ Y} (_ : d.act s x = y),
    LineFrame K y.left ≃ LineFrame K x.left
  scale : ∀ {T} (s : T ⟶ H) (x y : T ⟶ Y) (h : d.act s x = y) (r : Γ(T.left, ⊤)ˣ)
    (b : LineFrame K y.left),
    pull s x h (LineFrame.scale r b) = LineFrame.scale r (pull s x h b)
  one : ∀ {T} (x : T ⟶ Y) (b : LineFrame K x.left), pull 1 x (d.one x) b = b
  mul : ∀ {T} (s t : T ⟶ H) (x : T ⟶ Y) (b : LineFrame K (d.act s (d.act t x)).left),
    pull (s * t) x (d.mul s t x) b = pull t x rfl (pull s (d.act t x) rfl b)
  natural : ∀ {T W : Over (Spec (.of k))} (a : W ⟶ T) (s : T ⟶ H) (x y : T ⟶ Y) (h : d.act s x = y)
    (b : LineFrame K y.left),
    (pull s x h b).res a.left (show a.left ≫ x.left = (a ≫ x).left from rfl) =
      pull (a ≫ s) (a ≫ x) (y := a ≫ y) (by rw [← d.natural, h]) (b.res a.left rfl)

/-- The character by which the action pulls back a global generator. -/
@[expose] def FrameEigen (ρ : FrameAction d K) (b : LineFrame K (𝟙 Y.left))
    (χ : Γ(H.left, ⊤)ˣ) : Prop :=
  ∀ {T} (s : T ⟶ H) (x : T ⟶ Y),
    ρ.pull s x rfl (b.atPoint (d.act s x)) =
      LineFrame.scale (unitMap s.left χ) (b.atPoint x)

/-- A dualizing line in top degree on a proper scheme over the field. -/
@[expose] def TopLine (n : ℕ) (X : Over (Spec (.of k))) (L : InvertibleSheaf X.left) : Prop :=
  let _ : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  IsProper X.hom ∧ topologicalKrullDim X.left = n ∧ DualizingAt k X.left n L.obj

end Surfaces.Eff
