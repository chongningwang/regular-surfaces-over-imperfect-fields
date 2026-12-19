/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ScaleCharts
public import Surfaces.Eff.OverGlue

/-! # Gluing the scaling maps on the binary cover
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace Binary.Scaling

variable {k : Type u} [Field k] {D : Binary k} {n : ℕ} (w : Scaling D n)
  {T U : Over (Spec (.of k))}

theorem adjacent (s : T ⟶ Mu.group k n) (x : T ⟶ SpecOver k (D.Chart 0))
    (y : T ⟶ SpecOver k (D.Chart 1)) (e : x ≫ D.incl 0 = y ≫ D.incl 1) :
    (w.chart 0).act s x ≫ D.incl 0 = (w.chart 1).act s y ≫ D.incl 1 := by
  have ex : x.left ≫ D.ι 0 = y.left ≫ D.ι 1 := congrArg Over.Hom.left e
  let l := D.meet.lift x.left y.left ex
  have hx : l ≫ D.j 0 = x.left := D.meet.lift_fst ..
  have hy : l ≫ D.j 1 = y.left := D.meet.lift_snd ..
  let z : T ⟶ SpecOver k D.Overlap := Over.homMk l (by
    erw [← Over.w (specMap (D.inc 0)), ← Category.assoc]
    change (l ≫ D.j 0) ≫ _ = _
    erw [hx, Over.w])
  have xeq : z ≫ specMap (D.inc 0) = x := Over.OverMorphism.ext hx
  have yeq : z ≫ specMap (D.inc 1) = y := Over.OverMorphism.ext hy
  simpa only [xeq, yeq] using w.along_intersection s z

theorem agree (s : T ⟶ Mu.group k n) (i j : Fin 2) (x : T ⟶ SpecOver k (D.Chart i))
    (y : T ⟶ SpecOver k (D.Chart j)) (e : x ≫ D.incl i = y ≫ D.incl j) :
    (w.chart i).act s x ≫ D.incl i = (w.chart j).act s y ≫ D.incl j := by
  by_cases u : i = j
  · subst j
    have xy : x = y := by
      apply Over.OverMorphism.ext
      apply (cancel_mono (D.incl i).left).mp
      exact congrArg Over.Hom.left e
    rw [xy]
  rcases (show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact w.adjacent s _ _ e
  · exact (w.adjacent s _ _ e.symm).symm

theorem family : ∃ f : Mu.group k n ⊗ D.obj ⟶ D.obj,
    ∀ (U : Over (Spec (.of k))) (s : U ⟶ Mu.group k n) (i : Fin 2)
      (x : U ⟶ SpecOver k (D.Chart i)),
        lift s (x ≫ D.incl i) ≫ f = (w.chart i).act s x ≫ D.incl i := by
  let H := Mu.group k n
  let j := fun i ↦ H ◁ D.incl i
  have openJ (i : Fin 2) : IsOpenImmersion (j i).left :=
    MorphismProperty.of_isPullback (Family.left_square H (D.incl i)).flip inferInstance
  have cov (z : (H ⊗ D.obj).left) : ∃ i y, (j i).left y = z := by
    obtain ⟨i, y, hy⟩ := D.covered ((snd H D.obj).left z)
    refine ⟨i, show z ∈ Set.range (H ◁ D.incl i).left from ?_⟩
    rw [Scheme.Pullback.range_fst_of_isPullback (Family.left_square H (D.incl i))]
    exact ⟨y, hy⟩
  let F := fun i ↦ (w.chart i).act (fst H _) (snd H _) ≫ D.incl i
  obtain ⟨f, hf⟩ := over_glue j cov F (by
    intro U i l a b e
    have h := congrArg (· ≫ fst H D.obj) e
    have g := congrArg (· ≫ snd H D.obj) e
    simp only [j, Category.assoc, whiskerLeft_fst, whiskerLeft_snd] at h g
    simp only [F, ← Category.assoc, PointAction.natural, h]
    exact w.agree _ _ _ _ _ (by simpa only [Category.assoc] using g))
  refine ⟨f, ?_⟩
  intro U s i x
  have h : lift s (x ≫ D.incl i) = lift s x ≫ j i :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [j, H]) (by simp [j, H])
  rw [h, Category.assoc, hf]
  simp only [F, H, ← Category.assoc, PointAction.natural, lift_fst, lift_snd]

end Binary.Scaling

end

end Surfaces.Eff
