/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DiagonalMap

/-! # A scheme-theoretic fixed point gives a section of the associated family
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

variable {S : Scheme.{u}} {H A B C P T : Over S} [GrpObj H]
  {v : A ⟶ B} {d : PointAction H A} {c : PointAction H C}

variable {Z : Over S} {q : A ⊗ C ⟶ Z} {f : Z ⟶ B}

/-- Given a P-valued point fixed after every base change, the map to the
quotient with this coordinate descends to P × B. -/
theorem FiniteTorsor.fixed_section (h : FiniteTorsor d v) (g : FiniteTorsor (d.prod c) q)
    (w : q ≫ f = fst A C ≫ v) (x : P ⟶ C)
    (fixed : ∀ {U : Over S} (s : U ⟶ H) (a : U ⟶ P), c.act s (a ≫ x) = a ≫ x) :
    ∃ σ : P ⊗ B ⟶ P ⊗ Z, σ ≫ P ◁ f = 𝟙 _ ∧
      ∀ {U : Over S} (a : U ⟶ P) (b : U ⟶ A),
        lift a (b ≫ v) ≫ σ = lift a (lift b (a ≫ x) ≫ q) := by
  let j := lift (snd P A) (fst P A ≫ x)
  obtain ⟨l, hl, _⟩ := (h.prod_left P).descend (j ≫ q) (by
    intro U s y
    have t : ((PointAction.trivial H P).prod d).act s y ≫ j = (d.prod c).act s (y ≫ j) := by
      simp only [j, comp_lift, PointAction.prod_lift, PointAction.prod_snd,
        ← Category.assoc, PointAction.prod_fst]
      rw [fixed]
      rfl
    rw [← Category.assoc, t, g.invariant, Category.assoc])
  have e : l ≫ f = snd P B := by
    have := (h.prod_left P).effective
    apply Over.OverMorphism.ext
    rw [← cancel_epi (P ◁ v).left, ← Over.comp_left, ← Over.comp_left, ← Category.assoc,
      hl, whiskerLeft_snd, Category.assoc, w]
    simp only [j, lift_fst_assoc]
  refine ⟨lift (fst _ _) l, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simp [e]
  · intro U a b
    have m : lift a (b ≫ v) = lift a b ≫ P ◁ v :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [m, Category.assoc, comp_lift, hl, whiskerLeft_fst, comp_lift]
    simp only [j, lift_fst, ← Category.assoc, comp_lift, lift_snd]

end

end Surfaces.Eff
