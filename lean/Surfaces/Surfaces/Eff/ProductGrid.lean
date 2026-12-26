/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.GapLocal
public import Surfaces.Eff.DoubleFunction

/-! # The product of an elliptic overlap section and the binary gap -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff

universe u


open SpecPoint OpenSections

variable {k : Type u} [Field k] {T X Y : Over (Spec (.of k))}



namespace Binary

variable {D : Binary k} {F : Over (Spec (.of k))} {n : ℕ}

structure Patch (F : Over (Spec (.of k))) where
  A : F.left.Opens
  B : F.left.Opens
  cover : A ⊔ B = ⊤
  f : Γ(F.left, A ⊓ B)

namespace Patch

variable (P : Patch F) (p : Y ⟶ F) (x : Y ⟶ D.obj)

def grid (D : Binary k) (x : Y ⟶ D.obj) : DoubleCover Y.left where
  U := p.left ⁻¹ᵁ P.A
  V := p.left ⁻¹ᵁ P.B
  A := p.left ⁻¹ᵁ (P.A ⊓ P.B) ⊓ x.left ⁻¹ᵁ (D.ι 0).opensRange
  B := p.left ⁻¹ᵁ (P.A ⊓ P.B) ⊓ x.left ⁻¹ᵁ (D.ι 1).opensRange
  outer := congrArg (fun W ↦ p.left ⁻¹ᵁ W) P.cover
  inner := by
    rw [← inf_sup_left]
    have e : x.left ⁻¹ᵁ (D.ι 0).opensRange ⊔ x.left ⁻¹ᵁ (D.ι 1).opensRange = ⊤ :=
      congrArg (fun W ↦ x.left ⁻¹ᵁ W) D.two_charts
    rw [e, inf_eq_left.mpr le_top]
    rfl

theorem in_left : (P.grid p D x).overlap ≤ p.left ⁻¹ᵁ (P.A ⊓ P.B) :=
  inf_le_left.trans inf_le_left

theorem in_right : (P.grid p D x).overlap ≤ x.left ⁻¹ᵁ D.both :=
  le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)

def sectionValue : Γ(Y.left, (P.grid p D x).overlap) :=
  p.left.appLE _ _ (P.in_left p x) P.f * x.left.appLE _ _ (P.in_right p x) D.gapFunction

def productClass {Z : Over (Spec (.of k))} (q : Y ⟶ Z) :
    Cohomology ((pullback q.left).obj (𝟙_ Z.left.Modules)) 2 :=
  (P.grid p D x).ofFunction q.left (P.sectionValue p x)

theorem grid_ext (C C' : DoubleCover T.left) (u : C.U = C'.U) (v : C.V = C'.V)
    (a : C.A = C'.A) (b : C.B = C'.B) : C = C' := by
  cases C
  cases C'
  congr

theorem grid_test (a : T ⟶ Y) (w : D.Scaling n) (s : T ⟶ Mu.group k n)
    (t : T ⟶ D.obj) (e : a ≫ x = w.action.act s t) :
    (P.grid p D x).base a.left = P.grid (a ≫ p) D t := by
  have eq (i : Fin 2) : (a ≫ x).left ⁻¹ᵁ (D.ι i).opensRange =
      t.left ⁻¹ᵁ (D.ι i).opensRange := by rw [e, w.chart_stable]
  exact grid_ext (T := T) _ _ rfl rfl
    (congrArg ((a ≫ p).left ⁻¹ᵁ (P.A ⊓ P.B) ⊓ ·) (eq 0))
    (congrArg ((a ≫ p).left ⁻¹ᵁ (P.A ⊓ P.B) ⊓ ·) (eq 1))


variable {Z : Over (Spec (.of k))} (q : Y ⟶ Z)

theorem test (a : T ⟶ Y) {b : T.left ⟶ Z.left} (ha : a.left ≫ q.left = b)
    (C : DoubleCover T.left) (h : (P.grid p D x).base a.left = C)
    (i : T ⟶ F) (j : T ⟶ D.obj) (hi : a ≫ p = i) (hj : a ≫ x = j)
    (l : C.overlap ≤ i.left ⁻¹ᵁ (P.A ⊓ P.B)) (r : C.overlap ≤ j.left ⁻¹ᵁ D.both) :
    LineFrame.testClass a.left ha (P.productClass p x q) =
      C.ofFunction b (i.left.appLE _ _ l P.f * j.left.appLE _ _ r D.gapFunction) := by
  subst i j
  rw [productClass, DoubleCover.ofFunction_test _ _ a.left ha _ C h, sectionValue, map_mul]
  erw [← CommRingCat.comp_apply (p.left.appLE _ _ (P.in_left p x)),
    Scheme.Hom.appLE_comp_appLE, ← CommRingCat.comp_apply (x.left.appLE _ _ (P.in_right p x)),
    Scheme.Hom.appLE_comp_appLE]
  rfl

theorem test_weight (a c : T ⟶ Y) (w : D.Scaling n) (s : T ⟶ Mu.group k n)
    (i : a ≫ p = c ≫ p) (j : a ≫ x = w.action.act s (c ≫ x))
    (e : a.left ≫ q.left = c.left ≫ q.left) :
    LineFrame.testClass a.left e (P.productClass p x q) =
      ((Mu.value s)⁻¹).val • LineFrame.testClass c.left rfl (P.productClass p x q) := by
  let C := P.grid (c ≫ p) D (c ≫ x)
  have h : (P.grid p D x).base a.left = C := by
    rw [P.grid_test p x a w s _ j, i]
  have l := P.in_left (c ≫ p) (c ≫ x)
  have r := P.in_right (c ≫ p) (c ≫ x)
  have r' : C.overlap ≤ (w.action.act s (c ≫ x)).left ⁻¹ᵁ D.both := by
    rw [← j, ← h]
    exact a.left.preimage_mono (P.in_right p x)
  rw [P.test p x q a e C h _ _ i j l r', P.test p x q c rfl C rfl _ _ rfl rfl l r,
    w.gap_local s _ _ r r', mul_left_comm, DoubleCover.ofFunction_mul]

end Patch

end Binary

end Surfaces.Eff
