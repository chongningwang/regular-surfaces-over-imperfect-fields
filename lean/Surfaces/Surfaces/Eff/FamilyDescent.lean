/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ActionLaws
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Descent of the extended action through a smooth cover

On the two projections from the overlap, pullbacks of the family
agree on the dense subscheme by the action formula. Reducedness of the
overlap times the variety promotes this to an equality of morphisms.
Faithfully flat descent supplies the desired family on the group.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Family

variable {S : Scheme.{u}} {Y Z A B E X C : Over S} [GrpObj E]

theorem descend_over (q : Y ⟶ Z) [EffectiveEpi q.left] (r : Y ⟶ X)
    (agree : ∀ {W : Over S} (x y : W ⟶ Y), x ≫ q = y ≫ q → x ≫ r = y ≫ r) :
    ∃ f : Z ⟶ X, q ≫ f = r := by
  have rel {W : Scheme.{u}} (x y : W ⟶ Y.left) (e : x ≫ q.left = y ≫ q.left) :
      x ≫ r.left = y ≫ r.left := by
    let T := Over.mk (x ≫ Y.hom)
    let f : T ⟶ Y := Over.homMk x rfl
    let g : T ⟶ Y := Over.homMk y (by
      change y ≫ Y.hom = x ≫ Y.hom
      rw [← Over.w q, ← Category.assoc, ← Category.assoc, e])
    exact congrArg Over.Hom.left (agree f g (Over.OverMorphism.ext e))
  let f := EffectiveEpi.desc q.left r.left rel
  have fac : q.left ≫ f = r.left := EffectiveEpi.fac _ _ _
  have base : f ≫ X.hom = Z.hom := by
    rw [← cancel_epi q.left, ← Category.assoc, fac, Over.w, Over.w]
  exact ⟨Over.homMk f base, Over.OverMorphism.ext fac⟩

theorem effective (m : A ⟶ B) [Flat m.left] [QuasiCompact m.left] [Surjective m.left]
    (T : Over S) : EffectiveEpi (m ▷ T).left := by
  have : Flat (m ▷ T).left := MorphismProperty.of_isPullback (right_square m T).flip
    inferInstance
  have : QuasiCompact (m ▷ T).left :=
    MorphismProperty.of_isPullback (right_square m T).flip inferInstance
  have : Surjective (m ▷ T).left := MorphismProperty.of_isPullback (right_square m T).flip
    inferInstance
  infer_instance

variable (i : C ⟶ X) (d : PointAction E C)

theorem Agrees.cancel {m : A ⟶ E} [Flat m.left] [QuasiCompact m.left] [Surjective m.left]
    {f : E ⊗ X ⟶ X} (ag : Agrees d i m (m ▷ X ≫ f)) : Agrees d i (𝟙 E) f := by
  have := effective m C
  have eq : (E ◁ i) ≫ f = d.act (fst E C) (snd E C) ≫ i := by
    have h : m ▷ C ≫ (E ◁ i) ≫ f = m ▷ C ≫ d.act (fst E C) (snd E C) ≫ i := by
      rw [← Category.assoc, ← whisker_exchange, Category.assoc, ← Category.assoc (m ▷ C),
        d.natural, whiskerRight_fst, whiskerRight_snd]
      have w : A ◁ i = lift (fst A C) (snd A C ≫ i) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [w]
      exact ag _ _
    apply Over.OverMorphism.ext
    rw [← cancel_epi (m ▷ C).left]
    exact congrArg Over.Hom.left h
  intro T t x
  have w : lift t x ≫ E ◁ i = lift t (x ≫ i) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [← w, Category.assoc, eq, ← Category.assoc, d.natural, lift_fst, lift_snd,
    Category.comp_id]

theorem descend [Smooth A.hom] [IsSeparated X.hom] [IsIntegral X.left] [IsIntegral C.left]
    [IsDominant i.left] {m : A ⟶ E} [Smooth m.left] [QuasiCompact m.left] [Surjective m.left]
    {f : A ⊗ X ⟶ X} (ag : Agrees d i m f) :
    ∃ a : E ⊗ X ⟶ X, Agrees d i (𝟙 E) a := by
  let R := Limits.pullback m m
  let l : R ⟶ A := Limits.pullback.fst m m
  let r : R ⟶ A := Limits.pullback.snd m m
  have sq : IsPullback l.left r.left m.left m.left :=
    (IsPullback.of_hasPullback m m).map (Over.forget _)
  have : Smooth l.left := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Smooth R.hom := by rw [← Over.w l]; infer_instance
  have same : l ▷ X ≫ f = r ▷ X ≫ f := by
    apply ext_points i
    intro T t x
    have w (s : R ⟶ A) : lift t (x ≫ i) ≫ s ▷ X = lift (t ≫ s) (x ≫ i) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, ← Category.assoc, w, w, ag, ag, Category.assoc, Category.assoc,
      show l ≫ m = r ≫ m from Limits.pullback.condition]
  have := effective m X
  obtain ⟨a, ha⟩ := descend_over (m ▷ X) f (by
    intro T x y eq
    have e₁ : (x ≫ fst A X) ≫ m = (y ≫ fst A X) ≫ m := by
      simpa only [Category.assoc, whiskerRight_fst] using congrArg (· ≫ fst E X) eq
    have e₂ : x ≫ snd A X = y ≫ snd A X := by
      simpa only [Category.assoc, whiskerRight_snd] using congrArg (· ≫ snd E X) eq
    let w := lift (Limits.pullback.lift _ _ e₁) (x ≫ snd A X)
    have wl : w ≫ l ▷ X = x :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [w, l]) (by simp [w])
    have wr : w ≫ r ▷ X = y :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [w, r]) (by simp [w, e₂])
    exact congrArg (· ≫ f) wl.symm |>.trans (by
      rw [Category.assoc, same, ← Category.assoc, wr]))
  exact ⟨a, Agrees.cancel i d (m := m) (by rw [ha]; exact ag)⟩

end Family

end Surfaces.Eff
