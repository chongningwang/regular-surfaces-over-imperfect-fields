/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DualizingAt
public import Surfaces.Eff.TraceExcision
public import Surfaces.Eff.CanonicalUnique
import all Surfaces.Eff.TraceExcision

/-! # Transport of top-degree trace duality under cohomological pullback -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  [X.Over (Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]

theorem dualizing_pushforward_of_bijective
    (bij : ∀ M : Y.Modules, M.IsFinitePresentation → Function.Bijective (f.cohomologyPullback M 2))
    {W : X.Modules} (dual : DualizingAt k X 2 W) :
    DualizingAt k Y 2 ((pushforward f).obj W) := by
  obtain ⟨t, ht⟩ := dual
  let adj := pullbackPushforwardAdjunction f
  let base := HomIsOver.comp_over (f := f) (S := Spec (.of k))
  let T := (pushforward f).obj W
  let ε := adj.counit.app W
  let d := (t.comp (cohomologyMapBaseLinear k X ε 2)).comp (ProperExcision.pull f base T)
  refine ⟨d, fun M fp ↦ ?_⟩
  let l := LinearEquiv.ofBijective (ProperExcision.pull f base M) (bij M fp)
  have h := l.dualMap.bijective.comp
    ((ht ((pullback f).obj M) inferInstance).comp (adj.homEquiv M W).symm.bijective)
  convert h using 1
  funext b
  symm
  change (t.comp (cohomologyMapBaseLinear k X ((adj.homEquiv M W).symm b) 2)).comp
    (ProperExcision.pull f base M) = d.comp (cohomologyMapBaseLinear k Y b 2)
  unfold d
  rw [Adjunction.homEquiv_counit, cohomologyMapBaseLinear_comp]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, coe_cohomologyMapBaseLinear]
  exact congrArg (fun y ↦ t (cohomologyMap ε 2 y)) (f.cohomologyPullback_cohomologyMap b 2 x).symm

end Surfaces.Eff
