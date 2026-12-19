/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PairAction

/-! # Descending the product with a curve via a finite invariant map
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

namespace FiniteTorsor

/-- The quotient maps finitely to B × P. Pulling back over A recovers A × C. -/
theorem associated (h : FiniteTorsor d v) (π : C ⟶ P) [IsFinite π.left]
    (eq : ∀ {U : Over S} (s : U ⟶ H) (y : U ⟶ C), c.act s y ≫ π = y ≫ π) :
    ∃ (Z : Over S) (q : A ⊗ C ⟶ Z) (r : Z ⟶ B ⊗ P),
      IsFinite r.left ∧ FiniteTorsor (d.prod c) q ∧
        IsPullback q.left (fst A C).left (r ≫ fst B P).left v.left := by
  have : IsFinite (A ◁ π).left :=
    MorphismProperty.of_isPullback (Family.left_square A π).flip inferInstance
  obtain ⟨Z, q, r, hr, hq, sq⟩ :=
    (h.prod_right P).quotient (PointAction.prod_equivariant d π eq)
  refine ⟨Z, q, r, hr, hq, ?_⟩
  have pb := sq.paste_vert (Family.right_square v P)
  rwa [← Over.comp_left, whiskerLeft_fst, ← Over.comp_left] at pb

/-- Pulling back along a field extension, or taking a product with
any parameter scheme, gives another torsor. -/
theorem prod_left (h : FiniteTorsor d v) (P : Over S) :
    FiniteTorsor ((PointAction.trivial H P).prod d) (P ◁ v) := by
  have eq : Equivariant ((PointAction.trivial H P).prod d) d (snd P A) :=
    fun {_} s x ↦ PointAction.prod_snd s x
  refine h.of_square eq (Family.left_square P v) ?_
  intro U s x
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerLeft_fst, PointAction.prod_fst, Category.assoc,
      whiskerLeft_fst]
    rfl
  · rw [Category.assoc, whiskerLeft_snd, PointAction.prod_snd_assoc, h.invariant,
      Category.assoc, Category.assoc, whiskerLeft_snd]

end FiniteTorsor

end

end Surfaces.Eff
