/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SplitCanonical
public import Surfaces.Eff.FrameLink

/-! # Descent for the linearization induced by the universal torsor chart

We choose the generator on the universal chart over Y once. Its restriction
then gives a comparison on all test schemes, without any cover hypothesis
on the test scheme. The action below is transported from the quotient line.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.FiniteTorsor

universe u

open LineFrame
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {H T X Y : Over (Spec (.of k))}
  {q : Y ⟶ X} [GrpObj H] {d : PointAction H Y} {K : InvertibleSheaf Y.left}
  {L : InvertibleSheaf X.left} (h : FiniteTorsor d q)

/-- The universal marked point gives an identification over Y itself. -/
def canonicalLink (h : FiniteTorsor d q) (M : HopfModel H) (I : BiIntegral k M.A)
    {n : ℕ} (hy : TopLine n Y K) (hx : TopLine n X L) : Link K q.left L := by
  have := M.finite
  have := h.finite
  have := h.flat
  have : IsProper Y.hom := hy.1
  have := Scheme.IsSeparated.of_isSeparated Y.hom
  have := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have e := (h.chart M (𝟙 Y)).canonical hy hx (FiniteDuality.affineCover Y.left) I.generates
  rw [Category.id_comp] at e
  exact e

variable (i : Link K q.left L)

def liftFrames (h : FiniteTorsor d q) (i : Link K q.left L)
    (s : T ⟶ H) (x : T ⟶ Y) {y : T ⟶ Y} (e : d.act s x = y) :
    LineFrame K y.left ≃ LineFrame K x.left :=
  (along i y.left (show y.left ≫ q.left = x.left ≫ q.left by rw [← e, h.left])).trans
    (along i x.left rfl).symm

theorem liftFrames_spec (s : T ⟶ H) (x : T ⟶ Y) {y : T ⟶ Y} (e : d.act s x = y)
    {w} (hx : x.left ≫ q.left = w) (hy : y.left ≫ q.left = w) (b : LineFrame K y.left) :
    along i x.left hx (h.liftFrames i s x e b) = along i y.left hy b := by
  subst w
  exact Equiv.apply_symm_apply _ _

/-- Transport of the quotient linearization along an identification of lines. -/
def inducedAction (h : FiniteTorsor d q) (i : Link K q.left L) : FrameAction d K where
  pull := h.liftFrames i
  scale := by
    intro T s x y e u b
    have hy : y.left ≫ q.left = x.left ≫ q.left := by rw [← e, h.left]
    apply (along i x.left rfl).injective
    rw [h.liftFrames_spec i s x e rfl hy, along_scale, along_scale,
      h.liftFrames_spec i s x e rfl hy]
  one := by
    intro T x b
    apply (along i x.left rfl).injective
    exact h.liftFrames_spec i _ _ _ rfl rfl _
  mul := by
    intro T s t x b
    have he := (h.left s (d.act t x)).trans (h.left t x)
    apply (along i x.left rfl).injective
    rw [h.liftFrames_spec i _ x _ rfl he, h.liftFrames_spec i t x _ rfl (h.left t x),
      h.liftFrames_spec i s _ _ (h.left t x) he]
  natural := by
    intro T W a s x y e b
    have hy : y.left ≫ q.left = x.left ≫ q.left := by rw [← e, h.left]
    have hx : (a ≫ x).left ≫ q.left = a.left ≫ x.left ≫ q.left := Category.assoc _ _ _
    have hz : (a ≫ y).left ≫ q.left = a.left ≫ x.left ≫ q.left :=
      (Category.assoc _ _ _).trans (congrArg (a.left ≫ ·) hy)
    apply (along i (a ≫ x).left hx).injective
    rw [h.liftFrames_spec i _ _ _ hx hz]
    exact (along_res i x.left rfl a.left hx rfl _).symm.trans
      ((congrArg (fun c : LineFrame L (x.left ≫ q.left) ↦ c.res a.left rfl)
        (h.liftFrames_spec i s x e rfl hy b)).trans (along_res i y.left hy a.left hz rfl b))

end Surfaces.Eff.FiniteTorsor
