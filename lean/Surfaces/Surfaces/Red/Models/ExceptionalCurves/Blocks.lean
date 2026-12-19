/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.ExceptionalCurves.Definiteness

/-! # Exceptional blocks of a modification -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Model

open RegularSurface Modification Exceptional

universe u

variable {k l : Type u} [Field k] [Field l] {A : Model k} {Z : Scheme.{u}}

/-- The numerical condition still needed from relative minimality. -/
@[expose] def NoExceptionalFirstKind (A : Model k) (σ : A.X ⟶ Z) : Prop :=
  ∀ i : Vertex σ, ¬ (curveGenus k i.val = 0 ∧ A.regular.entry i.val i.val = -weight k i.val)

variable [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
  {σ : A.X ⟶ Z} [IsModification σ]

/-- Construct the block through a prime of a signed exceptional divisor.
Every prime of this component has zero coefficient in any strict transform. -/
theorem blocks (q : Z ⟶ Spec (.of l)) [LocallyOfFiniteType q]
    (cart : CartierMultiples Z) (minimal : A.NoExceptionalFirstKind σ)
    (G : SchemeWeilDivisor A.X) (supp : Supported σ G) (i) (hi : i ∈ G.support) :
    ∃ B : A.Block G i, ∀ j, B.e j ∉ Set.range (strictPrime σ) := by
  let t : Vertex σ := ⟨i, supp i hi⟩
  obtain ⟨C⟩ := component_cycle A.regular t q cart
  let B : A.Block G i := {
    ι := Component A.regular t
    finite := inferInstance
    e := curve A.regular t
    member := ⟨root A.regular t, rfl⟩
    cycle := C
    negative := fun j ↦ by
      have neg := C.diagonal_negative j
      unfold matrix at neg
      exact_mod_cast neg
    minimal := fun j ↦ minimal j.val
    rest := G - part A.regular t G
    orthogonal := orthogonal A.regular t supp
    decomp := (add_sub_cancel _ _).symm }
  refine ⟨B, ?_⟩
  change ∀ j : Component A.regular t, curve A.regular t j ∉ Set.range (strictPrime σ)
  exact fun j ↦ outside A.regular q j.val

end Surfaces.Red.Model
