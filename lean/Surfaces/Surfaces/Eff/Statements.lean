/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Curve
public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.OrderOfElement

/-! # Statements of effective nonvanishing over imperfect fields

We use top-degree duality for the canonical line and test numerical triviality on all
integral closed curves. The Albanese property is unpointed, even on a nonreduced
geometric fiber. The uniform bound has no assumption on the constant field.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open scoped MonoidalCategory

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- The uniform corollary allows a nontrivial extension of constants. -/
structure ProjectiveSurface : Prop where
  integral : IsIntegral X
  dimension : topologicalKrullDim X = 2
  regular : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)
  proper : IsProper (X ↘ Spec (.of k))
  ample : ∃ L : LineBundleClass X, L.IsAmple

/-- Geometric normality of the structure morphism. -/
@[expose] def GeomNormal : Prop :=
  geometrically IsNormalScheme (X ↘ Spec (.of k))

/-- The degree of the restriction to each integral closed curve vanishes. -/
@[expose] def NumTrivial (L : LineBundleClass X) : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] (i : C ⟶ X) [IsClosedImmersion i],
    C ↘ Spec (.of k) = i ≫ (X ↘ Spec (.of k)) → topologicalKrullDim C = 1 →
      intersectionNumber k i L = 0

/-- The para-abelian target need acquire a group law only over the algebraic closure. -/
@[expose] def ParaAbelian {P : Scheme.{u}} (π : P ⟶ Spec (.of k)) : Prop :=
  IsProper π ∧ ∃ (G : Over (Spec (.of (AlgebraicClosure k)))) (_ : GrpObj G) (fst : G.left ⟶ P),
    IsProper G.hom ∧ GeometricallyIntegral G.hom ∧
      IsPullback fst G.hom π (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))

/-- The Albanese universal property, without choosing any origin, as in SurfaceLib. -/
structure Albanese {P : Scheme.{u}} (π : P ⟶ Spec (.of k)) (a : X ⟶ P) : Prop where
  target : ParaAbelian k π
  overBase : a ≫ π = X ↘ Spec (.of k)
  universal : ∀ {Q : Scheme.{u}} (ρ : Q ⟶ Spec (.of k)), ParaAbelian k ρ →
    ∀ g : X ⟶ Q, g ≫ ρ = X ↘ Spec (.of k) → ∃! φ : P ⟶ Q, φ ≫ ρ = π ∧ a ≫ φ = g

/-- The structure map itself is an Albanese morphism. -/
@[expose] def TrivialAlbanese : Prop :=
  Albanese k X (𝟙 _) (X ↘ Spec (.of k))

/-- The three cases of eff, Theorem `thm:main`. -/
structure Cases (p : ℕ) (K : LineBundleClass X) : Prop where
  normal : GeomNormal k X → K ^ 12 = 1
  positive : ¬ GeomNormal k X → ¬ TrivialAlbanese k X →
    (p = 2 ∧ K ^ 12 = 1) ∨ (p = 3 ∧ K ^ 6 = 1)
  trivial : ¬ GeomNormal k X → TrivialAlbanese k X →
    (7 ≤ p → K = 1) ∧ (p = 2 ∨ p = 3 ∨ p = 5 → K ^ p = 1)

/-- Eff, Theorem `thm:main`, with exact constants in positive characteristic. -/
@[expose] def MainTheorem (p : ℕ) [CharP k p] : Prop :=
  0 < p → RegularSurface k X → ∀ ω : InvertibleSheaf X, IsCanonical k X ω →
    TestDegrees k X ω (· = 0) → Cases k X p (mk ω)

/-- Eff, Corollary `cor:uniform-bound`, including characteristic zero. -/
@[expose] def UniformBound (p : ℕ) [CharP k p] : Prop :=
  ProjectiveSurface k X → ∀ ω : InvertibleSheaf X, IsCanonical k X ω →
    TestDegrees k X ω (· = 0) → (mk ω) ^ 60 = 1 ∧ (p ≠ 5 → (mk ω) ^ 12 = 1)

/-- Eff, Theorem `thm:nef-anticanonical`. -/
@[expose] def NefBound (p : ℕ) [CharP k p] : Prop :=
  0 < p → RegularSurface k X → ∀ ω : InvertibleSheaf X, IsCanonical k X ω →
    TestDegrees k X ω (· ≤ 0) → TrivialAlbanese k X → ¬ GeomNormal k X →
    ∀ L : LineBundleClass X, NumTrivial k X L →
      (7 ≤ p → L = 1) ∧ (p = 2 ∨ p = 3 ∨ p = 5 → L ^ p = 1)

/-- The order is nonzero, and no mixed order such as 6 or 10 occurs. -/
@[expose] def AllowedOrder (p n : ℕ) : Prop :=
  n = 1 ∨ n = 2 ∨ ((p = 3 ∨ p = 5) ∧ n = p)

/-- Eff, Corollary `cor:torsion-all-characteristics`. -/
@[expose] def PicardBound (p : ℕ) [CharP k p] : Prop :=
  RegularSurface k X → ∀ ω : InvertibleSheaf X, IsCanonical k X ω →
    TestDegrees k X ω (· = 0) → TrivialAlbanese k X →
    ∀ L : LineBundleClass X, NumTrivial k X L →
      AllowedOrder p (orderOf L) ∧ L ^ 30 = 1

variable {k X}

theorem projective (h : RegularSurface k X) : ProjectiveSurface k X :=
  ⟨h.integral, h.dimension, h.regular, h.proper, h.ample⟩

theorem ProjectiveSurface.withConstants (h : ProjectiveSurface k X)
    (c : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X)) :
    RegularSurface k X :=
  ⟨h.integral, h.dimension, h.regular, h.proper, h.ample, c⟩

theorem numTrivial_mk (ω : InvertibleSheaf X) :
    NumTrivial k X (mk ω) ↔ TestDegrees k X ω (· = 0) :=
  (testDegrees_iff_intersection k ω (· = 0)).symm

theorem NumTrivial.nef_neg {ω : InvertibleSheaf X} (h : NumTrivial k X (mk ω)) :
    TestDegrees k X ω (· ≤ 0) := by
  intro C _ _ i _ hi dim
  exact ((numTrivial_mk ω).mp h C i hi dim).le

end Surfaces.Eff
