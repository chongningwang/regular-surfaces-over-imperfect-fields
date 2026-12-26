/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SplitBundle
public import Surfaces.Eff.SplitLift

/-! # Descent of a dualizing module along a split finite flat cover -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red Surfaces.Eff.FiniteDuality

namespace Surfaces.Eff.QuotientTrace

universe u


variable {X Y : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] {f : Y ⟶ X} [f.IsOver (Spec (.of k))] [IsFinite f]
    {K : Y.Modules} {n : ℕ} {t : Cohomology K n →ₗ[k] k}

theorem Split.descend [IsLocallyNoetherian X] [Flat f] [LocallyOfFinitePresentation f]
    [K.IsFinitePresentation] (s : Split f) (hK : isFiniteLocallyFree Y K)
    (can : DualizingAt k Y n K) :
    ∃ W : FiniteLocallyFreeSheaf X, DualizingAt k X n W.obj := by
  obtain ⟨t, ht⟩ := can
  let P := (pushforward f).obj K
  have : P.IsFinitePresentation := isFinitePresentation_pushforward_of_isFinite f K
  let η := (pullbackPushforwardAdjunction f).unit
  let T := (upstairs f t P (𝟙 P)).comp (cohomologyMapBaseLinear k X (η.app P) n)
  let pick (M : X.Modules) [M.IsFinitePresentation] (l : Module.Dual k (Cohomology M n)) :=
    (upstairs_bijective f ht M).surjective
      (l.comp (cohomologyMapBaseLinear k X (s.ret M) n))
  let b (M : X.Modules) [M.IsFinitePresentation] (l : Module.Dual k (Cohomology M n)) :
      M ⟶ P := (pick M l).choose
  have spec (M : X.Modules) [M.IsFinitePresentation] (l : Module.Dual k (Cohomology M n)) :
      upstairs f t M (b M l) = l.comp (cohomologyMapBaseLinear k X (s.ret M) n) :=
    (pick M l).choose_spec
  suffices Nonempty (Lifts T) from this.some.represents (isFiniteLocallyFree_pushforward f hK)
  refine ⟨⟨b, ?_, ?_⟩⟩
  · intro M _ l
    have a := upstairs_natural f t (b M l) (𝟙 P)
    rw [Category.comp_id, spec] at a
    unfold T
    rw [LinearMap.comp_assoc, ← cohomologyMapBaseLinear_comp,
      ← (pullbackPushforwardAdjunction f).unit_naturality (b M l),
      cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc, ← a,
      LinearMap.comp_assoc, ← cohomologyMapBaseLinear_comp, s.ret_unit,
      cohomologyMapBaseLinear_id, LinearMap.comp_id]
  · intro M N _ _ a l
    apply (upstairs_bijective f ht M).injective
    rw [spec, upstairs_natural, spec, LinearMap.comp_assoc, LinearMap.comp_assoc,
      ← cohomologyMapBaseLinear_comp, ← cohomologyMapBaseLinear_comp, s.natural]

end Surfaces.Eff.QuotientTrace
