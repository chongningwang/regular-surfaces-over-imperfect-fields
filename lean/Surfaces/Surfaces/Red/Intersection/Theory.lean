/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Modification
public import Surfaces.Red.Intersection.RiemannRoch

/-! # Surface cohomology inputs shared by adjunction and the nef square inequality -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K : SchemeWeilDivisor X}

theorem prime_curve (h : RegularSurface k X) (t : CodimensionOnePoint X) :
    let _ := curveOver k t
    (prime t).subscheme.IsCurveOver k := by
  intro over
  have := h.proper
  exact Scheme.isCurveOver_iff.mpr ⟨inferInstance,
    inferInstanceAs (IsProper ((prime t).subschemeι ≫ (X ↘ Spec (.of k)))), h.curveDim t⟩

/-- Only the surface finiteness and duality theorems are required from outside. -/
structure SerreTheory (h : RegularSurface k X) (K : SchemeWeilDivisor X) : Prop where
  finite : ∀ L : InvertibleSheaf X, ∀ i < 3,
    FiniteDimensional k (Scheme.Modules.Cohomology L.obj i)
  dual : SerreRanks k (h.line K)

theorem SerreTheory.bounds (S : h.SerreTheory K) : CohomologyBounds k X := by
  refine ⟨S.finite, fun t L ↦ ?_⟩
  let _ := curveOver k t
  have := h.prime_curve t
  exact Modification.vanish k L

theorem SerreTheory.adjunction (S : h.SerreTheory K) (t : CodimensionOnePoint X) :
    row h t K + h.entry t t = 2 * (curveGenus k t : ℤ) - 2 * weight k t :=
  h.adjunction_of_serre S.bounds S.dual t

end Surfaces.Red.RegularSurface
