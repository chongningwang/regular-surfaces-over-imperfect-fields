/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SplitUnit
public import Surfaces.Eff.FiniteTrace

/-! # Trace pairings on the pushforward of an upstairs dualizing module -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red Surfaces.Eff.FiniteDuality

namespace Surfaces.Eff.QuotientTrace

universe u


variable {X Y : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsFinite f]
    {K : Y.Modules} {n : ℕ} {t : Cohomology K n →ₗ[k] k}

/-- Pair a map into the direct image with cohomology of the pulled-back test object. -/
def upstairs (t : Cohomology K n →ₗ[k] k) (M : X.Modules) [M.IsQuasicoherent]
    (a : M ⟶ (pushforward f).obj K) :
    Module.Dual k (Cohomology ((pushforward f).obj ((pullback f).obj M)) n) :=
  (t.comp (cohomologyMapBaseLinear k Y
    (((pullbackPushforwardAdjunction f).homEquiv M K).symm a) n)).comp
      (leray f k ((pullback f).obj M) n).toLinearMap

theorem upstairs_bijective (h : IsTrace t) (M : X.Modules) [M.IsFinitePresentation] :
    Function.Bijective (upstairs f t M) :=
  (leray f k ((pullback f).obj M) n).dualMap.bijective.comp
    ((h _ (inferInstanceAs ((pullback f).obj M).IsFinitePresentation)).comp
      ((pullbackPushforwardAdjunction f).homEquiv M K).symm.bijective)

theorem upstairs_natural (t : Cohomology K n →ₗ[k] k)
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (a : M ⟶ N)
    (b : N ⟶ (pushforward f).obj K) :
    upstairs f t M (a ≫ b) = (upstairs f t N b).comp
      (cohomologyMapBaseLinear k X ((pushforward f).map ((pullback f).map a)) n) := by
  unfold upstairs
  rw [Adjunction.homEquiv_naturality_left_symm, cohomologyMapBaseLinear_comp]
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, leray]
  rw [Scheme.Hom.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage_naturality]

end Surfaces.Eff.QuotientTrace
