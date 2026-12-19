/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Projection

/-! # Numerical adjunction from duality on a possibly singular prime curve -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

open RegularSurface

abbrev row (h : RegularSurface k Y) (i : CodimensionOnePoint Y) :=
  h.pairing (Finsupp.single i 1)

/-- The weight over k, computed directly on the integral prime curve. -/
@[expose] def weight (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (t : CodimensionOnePoint Y) : ℤ :=
  let _ := curveOver k t
  Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (prime t).subscheme).obj 0)

theorem row_dvd (h : RegularSurface k Y) (t : CodimensionOnePoint Y)
    (D : SchemeWeilDivisor Y) : weight k t ∣ row h t D := by
  let _ := curveOver k t
  have := h.proper
  have : IsIntegral (prime t).subscheme := by infer_instance
  rw [row, h.pairing_eq_degree]
  exact finrank_cohomology_zero_trivial_dvd_intersectionNumber k (prime t).subschemeι
    (isField_of_universallyClosed k ((prime t).subschemeι ≫ (Y ↘ Spec (.of k)))) _

@[expose] def curveGenus (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (t : CodimensionOnePoint Y) : ℕ :=
  let _ := curveOver k t
  Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (prime t).subscheme).obj 1)

/-- Duality for the restriction of O(K+T). The two rank identities are the
cohomological input needed from the adjunction isomorphism and curve duality. -/
def AdjointDuality (h : RegularSurface k Y) (K : SchemeWeilDivisor Y)
    (t : CodimensionOnePoint Y) : Prop :=
  let _ := curveOver k t
  ∃ L : InvertibleSheaf (prime t).subscheme,
    pullback (prime t).subschemeι
      (h.line K * (LineBundleClass.mk (h.cartier t).toInvertibleSheaf)⁻¹) =
      LineBundleClass.mk L ∧
    Module.finrank k (Scheme.Modules.Cohomology L.obj 0) = curveGenus k t ∧
    (Module.finrank k (Scheme.Modules.Cohomology L.obj 1) : ℤ) = weight k t

theorem adjunction {h : RegularSurface k Y} {K : SchemeWeilDivisor Y}
    {t : CodimensionOnePoint Y} (dual : AdjointDuality h K t) :
    row h t K + h.entry t t = 2 * (curveGenus k t : ℤ) - 2 * weight k t := by
  let _ := curveOver k t
  have := h.proper
  have : IsIntegral (prime t).subscheme := by infer_instance
  obtain ⟨L, rep, h0, h1⟩ := dual
  rw [row, h.pairing_eq_degree, entry, ← intersectionNumber_mul_of_isClosedImmersion k
    (prime t).subschemeι (x := Y ↘ Spec (.of k)) rfl (h.curveDim t), intersectionNumber_def,
    rep, eulerDegree_mk, InvertibleSheaf.eulerDegree_eq_finrank_sub, h0, h1]
  unfold curveGenus weight
  ring

end Surfaces.Red
