/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.ResolutionGeometry
public import Surfaces.Red.Models.Resolution.RulingFiber

/-! # Resolution geometry with function field degrees on the ruling -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

/-- Produce the general fiber and its numerical equations for the actual
maps of exceptional primes to the base. No section is required. -/
@[expose] def HorizontalFibers (l : Type u) [Field l] (p : ℕ) : Prop :=
  RulingLaw l p fun {Y _ _} r σ _ ↦
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (R : ExceptionalData Y.regular p ι),
      Nonempty (RulingFiber r σ R)

/-- The section criterion, its constant field and verticality follow from the
geometry of maps of proper curves to the normal base. -/
theorem HorizontalFibers.intersections {l : Type u} [Field l] {p : ℕ}
    (fibers : HorizontalFibers l p) : HorizontalIntersections l p := by
  intro Z integral normal noeth dvr base A minimal P η dual rep _ Y B reach stop r cartier
    D M F Q strictK mov ne fixed eq rows
  obtain ⟨ι, fintype, dec, R, ⟨I⟩⟩ :=
    fibers A minimal P η dual rep B reach stop r cartier D M F Q strictK mov ne fixed eq rows
  exact ⟨ι, fintype, dec, R, ⟨I.intersections⟩⟩

/-- The seven inputs with the general fiber supplied before the section argument. -/
structure FiberGeometry (k : Type u) [Field k] (p : ℕ) [ExpChar k p] : Prop where
  existence : ResolutionExistence k p
  canonical : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    CanonicalComparison l
  moving : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    MovingComparison l
  terminal : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    TerminalRulings l p
  fiberData : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    HorizontalFibers l p
  supports : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    RuledSupports l
  fibers : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    RuledFibers l

/-- Restore the previous interface by proving the three geometric implications. -/
theorem FiberGeometry.intersections {k : Type u} [Field k] {p : ℕ} [ExpChar k p]
    (G : FiberGeometry k p) : IntersectionGeometry k p where
  existence := G.existence
  canonical := G.canonical
  moving := G.moving
  terminal := G.terminal
  sectionData l := HorizontalFibers.intersections (G.fiberData l)
  supports := G.supports
  fibers := G.fibers

end Surfaces.Red
