/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # The regular case of the red paper

The target is a proposition, with no assumed proof. Projectivity over a field is expressed
by properness and an ample invertible sheaf. Regularity refers to stalks, not smoothness.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

variable (k : Type u) [Field k] (S : Scheme.{u}) [S.Over (Spec (.of k))]

/-- The surface and constant-field hypotheses common to Theorems 1.2 and 4.1. -/
structure RegularSurface : Prop where
  integral : IsIntegral S
  dimension : topologicalKrullDim S = 2
  regular : ∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)
  proper : IsProper (S ↘ Spec (.of k))
  ample : ∃ L : LineBundleClass S, L.IsAmple
  constants : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k S)

/-- Top-degree Serre duality on coherent sheaves, formulated using a single trace. -/
@[expose] def IsCanonical (ω : InvertibleSheaf S) : Prop :=
  ∃ tr : Scheme.Modules.Cohomology ω.obj 2 →ₗ[k] k,
    ∀ M : S.Modules, M.IsFinitePresentation →
      Function.Bijective (fun f : M ⟶ ω.obj ↦
        tr.comp (Scheme.Modules.cohomologyMapBaseLinear k S f 2))

/-- Test the canonical degree on every integral closed curve, including singular curves.
The test for nefness of the anticanonical class is nonpositivity of this degree. -/
@[expose] def TestDegrees (ω : InvertibleSheaf S) (test : ℤ → Prop) : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] (i : C ⟶ S) [IsClosedImmersion i],
    C ↘ Spec (.of k) = i ≫ (S ↘ Spec (.of k)) → topologicalKrullDim C = 1 →
      test (Scheme.Modules.eulerCharBelow k C ((Scheme.Modules.pullback i).obj ω.obj) 2 -
        Scheme.Modules.eulerCharBelow k C (InvertibleSheaf.trivial C).obj 2)

/-- Target of Theorem 1.2 for the given field and structure map. -/
def RegularCase (p : ℕ) [CharP k p] : Prop :=
  7 ≤ p → RegularSurface k S → ∀ ω : InvertibleSheaf S, IsCanonical k S ω →
    TestDegrees k S ω (· ≤ 0) → GeometricallyIntegral (S ↘ Spec (.of k))

/-- Separate the two reducedness arguments of §5 from geometric irreducibility in §2. -/
theorem regularCase_of_branches (p : ℕ) [CharP k p]
    (irr : RegularSurface k S → GeometricallyIrreducible (S ↘ Spec (.of k)))
    (trivial : 7 ≤ p → RegularSurface k S → ∀ ω : InvertibleSheaf S, IsCanonical k S ω →
      TestDegrees k S ω (· = 0) → GeometricallyReduced (S ↘ Spec (.of k)))
    (other : 7 ≤ p → RegularSurface k S → ∀ ω : InvertibleSheaf S, IsCanonical k S ω →
      TestDegrees k S ω (· ≤ 0) → ¬ TestDegrees k S ω (· = 0) →
      GeometricallyReduced (S ↘ Spec (.of k))) :
    RegularCase k S p := by
  intro hp hS ω hω hnef
  have := irr hS
  have : GeometricallyReduced (S ↘ Spec (.of k)) := by
    by_cases h : TestDegrees k S ω (· = 0)
    · exact trivial hp hS ω hω h
    · exact other hp hS ω hω hnef h
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

end Surfaces.Red
