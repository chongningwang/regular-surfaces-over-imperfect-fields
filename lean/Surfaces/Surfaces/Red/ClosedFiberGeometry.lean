/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.FiberGeometry
public import Surfaces.Red.Models.Resolution.ClosedRulingFiber

/-! # General fibers over closed points in the separably closed case -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

/-- Supply the closed image of the prime fiber and identify its residue degree. -/
@[expose] def HorizontalClosedFibers (l : Type u) [Field l] (p : ℕ) : Prop :=
  RulingLaw l p fun {Y _ _} r σ _ ↦
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (R : ExceptionalData Y.regular p ι),
      Nonempty (ClosedRulingFiber r σ R)

/-- The parity step for one ruling law over a separably closed field. -/
theorem HorizontalClosedFibers.toHorizontalFibers {l : Type u} [Field l] [IsSepClosed l]
    {p : ℕ} (fibers : HorizontalClosedFibers l p) (hp : p ≠ 2) : HorizontalFibers l p := by
  intro Z integral normal noeth dvr base A minimal P η dual rep _ Y B reach stop r cartier
    D M F Q strictK mov ne fixed eq rows
  obtain ⟨ι, fintype, dec, R, ⟨I⟩⟩ :=
    fibers A minimal P η dual rep B reach stop r cartier D M F Q strictK mov ne fixed eq rows
  exact ⟨ι, fintype, dec, R, ⟨I.toRulingFiber hp⟩⟩

/-- The seven inputs with the general fiber over a closed point of the base. -/
structure ClosedFiberGeometry (k : Type u) [Field k] (p : ℕ) [ExpChar k p] : Prop where
  existence : ResolutionExistence k p
  canonical : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    CanonicalComparison l
  moving : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    MovingComparison l
  terminal : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    TerminalRulings l p
  fiberData : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    HorizontalClosedFibers l p
  supports : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    RuledSupports l
  fibers : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    RuledFibers l

/-- Every finite extension of the ground field is again separably closed.
This covers the fields quantified over in the resolution argument. -/
theorem ClosedFiberGeometry.toFiberGeometry {k : Type u} [Field k] [IsSepClosed k]
    {p : ℕ} [ExpChar k p] (G : ClosedFiberGeometry k p) (hp : p ≠ 2) : FiberGeometry k p where
  existence := G.existence
  canonical := G.canonical
  moving := G.moving
  terminal := G.terminal
  fiberData l _ _ _ _ :=
    have : IsSepClosed l := Algebra.IsAlgebraic.isSepClosed (F := k)
    HorizontalClosedFibers.toHorizontalFibers (G.fiberData l) hp
  supports := G.supports
  fibers := G.fibers

end Surfaces.Red
