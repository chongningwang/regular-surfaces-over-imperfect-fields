/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Local.ChartPair
public import Surfaces.Red.Models.Local.ChartShrink

/-! # Castelnuovo contraction on regular projective surfaces -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}}

open RegularSurface

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] (h : RegularSurface k X)
  {i : CodimensionOnePoint X}

/-- On a smaller image chart around the contraction point, two sections
generate the ideal everywhere upstairs. Its square therefore has the
expected sections even though the inverse image need not be affine. -/
theorem square_chart (first : (prime i).IsExceptionalCurveOfFirstKind) :
    ∃ B : Image k (prime i) (i : X), SupportingChart h i (B.f ⁻¹ᵁ B.W) ∧
      ((prime i) ^ 2).sections (B.f ⁻¹ᵁ B.W) = (prime i).sections (B.f ⁻¹ᵁ B.W) ^ 2 := by
  obtain ⟨B, chart⟩ := contract_chart h first
  let I := prime i
  have eff := first.isEffectiveCartier
  have := eff.isInvertible_sheaf
  obtain ⟨a, b, cov⟩ := chart_pair h first chart
  let D := I.sheaf.nonvanishingLocus a ⊔ I.sheaf.nonvanishingLocus b
  obtain ⟨W, aff, mem, iso, chart', le⟩ := B.shrink h chart D cov
  let C : Image k I (i : X) := { B with W := W, aff := aff, mem := mem, sections := iso }
  refine ⟨C, chart', ?_⟩
  have inc : B.f ⁻¹ᵁ W ≤ B.f ⁻¹ᵁ B.W :=
    le.trans (sup_le (I.sheaf.nonvanishingLocus_le a) (I.sheaf.nonvanishingLocus_le b))
  let j := homOfLE inc
  refine square_of_pair I eff (chart_splits h first chart')
    (I.sheaf.presheaf.map j.op a) (I.sheaf.presheaf.map j.op b) ?_
  dsimp only
  rw [nonvanishingLocus_map, nonvanishingLocus_map, ← inf_sup_left, inf_eq_left.mpr le]

end Surfaces.Red.LinearSystem

namespace Surfaces.Red

open RegularSurface LinearSystem

universe u

variable {k : Type u} [Field k] {X Z : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Each exceptional curve of the first kind admits a projective contraction
with a regular image point over the original ground field. -/
theorem RegularSurface.castelnuovo (h : RegularSurface k X) : Castelnuovo k X := by
  intro i first
  obtain ⟨B, chart, sq⟩ := square_chart h first
  obtain ⟨a, ha, b, hb, span⟩ := first_order h first chart
  rw [sq] at span
  exact ⟨B.Y, B.over, B.integral, B.proper, B.ample, B.f, B.comm, B.U, B.complement,
    fun x eq ↦ (prime_mem i x).mp ((B.fibre x).mp eq), B.iso,
    B.generators first ⟨a, ha, b, hb, span⟩⟩

/-- A minimal resolution has no exceptional prime of genus zero and
self-intersection equal to minus its weight. -/
theorem Desingularization.Minimal.no_first_kind {base : Z ⟶ Spec (.of k)}
    {A : Desingularization base} (minimal : A.Minimal) (i : CodimensionOnePoint A.Y)
    (closed : IsClosed {A.σ (i : A.Y)}) :
    ¬ (curveGenus k i = 0 ∧ A.regular.entry i i = -weight k i) :=
  minimal.exclude_first_kind A.regular.castelnuovo i closed

end Surfaces.Red
