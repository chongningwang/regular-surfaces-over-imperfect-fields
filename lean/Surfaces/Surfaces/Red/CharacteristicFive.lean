/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.KTrivial
public import Mathlib.Data.Fintype.BigOperators

/-! # Boundary test for the numerical obstruction

The two vertices have self-intersections -3 and -2 as in Proposition 4.9. This is a
witness for the numerical hypotheses, independent of the scheme in Theorem 6.1.
-/

public section

namespace Surfaces.Red.CharacteristicFive

/-- False labels E₁, true labels E₂. -/
def sectionFive : SectionData 5 Bool where
  o := false
  b := 1
  genus := 0
  n i := if i then 2 else 3
  a i := if i then 1 else 2
  c i := if i then 1 else 2
  d _ := 0
  m i := if i then 1 else 2
  v _ := 0
  edge i j := if i = j then 0 else 1
  diagonal i := by simp
  connected
    | false => .refl
    | true => .single (by decide)
  odd := by decide
  negative := by decide
  moving := 0
  rest := 0
  positiveCoeff := by decide
  fiberEq := by decide
  balance := by decide
  adjunction := by decide
  sectionEq := by decide
  rootCut := by decide
  cut := by decide
  projection := by decide

/-- A single surviving (-1)-curve of multiplicity two. -/
def fiberFive : SpecialFiber sectionFive Unit where
  r := 1
  components := {()}
  curves := {()}
  mult _ := 2
  deg _ := 1
  inter _ := 1
  incidence _ j := if j then 1 else 0
  base := by decide
  multiplicity := by decide
  degree := by decide
  total := by decide
  lower := by decide
  history := .first () (by simp) (by decide) (by decide) (by simp)
  minimal := by decide
  canonical := by decide
  pullback := by decide

/-- The numerical inputs are consistent at the sharp characteristic. -/
theorem attainable : ∃ D : SectionData 5 Bool,
    D.c D.o = 2 ∧ Nonempty (SpecialFiber D Unit) :=
  ⟨sectionFive, rfl, ⟨fiberFive⟩⟩

end Surfaces.Red.CharacteristicFive
