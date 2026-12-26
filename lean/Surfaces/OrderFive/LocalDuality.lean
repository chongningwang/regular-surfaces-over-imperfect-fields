/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import Eff.YExample
import OrderFive.Duality
import OrderFive.Tensor

/-! # The single duality statement needed on the characteristic-five quotient -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open Red61.Fields SurfaceLib.Canonical

namespace Surfaces.Eff.OrderFive

noncomputable section

open ModuleComparison

/-- The two trace conventions impose equivalent conditions, including coherence. -/
theorem trace_iff {k : Type} [Field k] {X : Scheme.{0}} [X.Over (Spec (.of k))]
    (M : X.Modules) (n : ℕ) :
    Nonempty (TopDuality k (X ↘ Spec (.of k)) n M) ↔
      M.IsFinitePresentation ∧ DualizingAt k X n M := by
  constructor
  · rintro ⟨d⟩
    exact ⟨d.finitePresentation, legacy_dual d⟩
  rintro ⟨fp, t, h⟩
  let E (N : X.Modules) := legacyEquiv k N n
  let r := t.comp (E M).toLinearMap
  refine ⟨fp, r, fun N fin ↦ ?_⟩
  have bij := (E N).dualMap.bijective.comp (h N fin)
  refine (show (E N).dualMap ∘ (fun f : N ⟶ M ↦ t.comp (cohomologyMapBaseLinear k X f n)) =
      tracePairing k (X ↘ Spec (.of k)) n r N from ?_) ▸ bij
  funext f
  apply LinearMap.ext
  intro x
  exact congrArg t (legacy_natural f x).symm

/-- Top duality for the normalized determinant on the explicit quotient alone. -/
def YDuality : Prop :=
  let _ : _root_.Eff.Y.Over (Spec (.of ell)) := ⟨_root_.Eff.yToBase⟩
  _root_.Eff.yOmega.IsFinitePresentation ∧ DualizingAt ell _root_.Eff.Y 2 _root_.Eff.yOmega

theorem yDuality_iff :
    YDuality ↔ Nonempty (TopDuality ell _root_.Eff.yToBase 2 _root_.Eff.yOmega) := by
  let _ : _root_.Eff.Y.Over (Spec (.of ell)) := ⟨_root_.Eff.yToBase⟩
  exact (trace_iff (k := ell) _root_.Eff.yOmega 2).symm

theorem of_adjunction (adj : ClassicalAdjunction) : YDuality :=
  yDuality_iff.mpr ⟨_root_.Eff.yDifferentialLineDuality adj⟩

end

end Surfaces.Eff.OrderFive
