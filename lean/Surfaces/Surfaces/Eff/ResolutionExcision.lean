/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ExcisionSquare
public import Surfaces.Eff.ExceptionalSupport
public import Surfaces.Eff.EdgeVanishing
import all Surfaces.Eff.DirectImageEdge

/-! # Reduction of excision to auxiliary sheaves on the resolution -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

/-- Approximate any coherent sheaf upstairs by one with vanishing first
cohomology over each affine chart downstairs. Only the values on the
isomorphism locus must be preserved. -/
@[expose] def ResolutionApproximation (k : Type u) [Field k] : Prop :=
  ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsNormalScheme Y] [IsIntegral Y]
    [IsNoetherian Y] [IsProper (Y ↘ Spec (.of k))]
    (A : Desingularization (Y ↘ Spec (.of k))) (G : A.Y.Modules), G.IsFinitePresentation →
    ∃ (B : A.Y.Modules) (_ : B.IsFinitePresentation) (e : B ⟶ G),
      (∀ V ≤ A.σ ⁻¹ᵁ A.σ.isoLocus, Function.Bijective (e.app V)) ∧
      ∀ U : Y.Opens, IsAffineOpen U → Subsingleton (cohomologyOn B 1 (A.σ ⁻¹ᵁ U))

/-- The unit is injective in degree two. The fiber product of the unit and
the direct image of the approximation supplies the change of coefficients. -/
theorem properExcision {k : Type u} [Field k] (approx : ResolutionApproximation k) :
    ProperExcision k := by
  intro Y _ _ _ _ _ A M fp
  let G := (pullback A.σ).obj M
  obtain ⟨B, hb, e, iso, van⟩ := approx A G inferInstance
  have := coherent_surface_image A.regular A.σ A.comm B
  have := coherent_surface_image A.regular A.σ A.comm G
  have inj : ProperExcision.EdgeInjective A.σ B := ProperExcision.edge_of_vanishing A.σ B van
  refine ProperExcision.square A.σ M e ?_ inj (ProperExcision.unit_injective A M)
  apply isIso_restrictFunctor_map_of_isIso_app
  intro V hv
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  rw [pushforward_map_app]
  exact iso _ (A.σ.preimage_mono hv)

end Surfaces.Eff
