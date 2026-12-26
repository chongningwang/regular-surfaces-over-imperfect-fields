/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.FormIso

/-! # Duality for the explicit order-five determinant -/

open Red61 Red61.Fields Red61.Charts Red61.Contraction Red61.AffineGluing
open Red61.LocalCoordinates Eff SurfaceLib.LineBundle
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red

namespace Surfaces.Eff.OrderFive

noncomputable section
set_option backward.isDefEq.respectTransparency false


open QuotientTrace

private local instance : S.Over (Spec (.of ell)) := ⟨sToBase⟩
private local instance : Y.Over (Spec (.of ell)) := ⟨yToBase⟩

private theorem dual_element (k : Type) [Field k] {V : Type} [AddCommGroup V] [Module k V]
    {x : V} (h : x ≠ 0) : ∃ l : Module.Dual k V, l x = 1 :=
  Module.Projective.exists_dual_eq_one k h

/-- A nonzero top class detects a composite through any canonical line.
The normalized splitting makes restriction back to the quotient a left inverse. -/
theorem detects_class (W : InvertibleSheaf Y) (can : IsCanonical ell Y W) :
    ∃ (a : yTop ⟶ W.obj) (b : W.obj ⟶ Weight.A), a ≫ b ≠ 0 := by
  have : rho.IsOver (Spec (.of ell)) := ⟨rho_over_ell⟩
  have := Weight.presentation
  have := Weight.top
  obtain ⟨x, hx⟩ := exists_ne (0 : Cohomology yTop 2)
  obtain ⟨l, hl⟩ := dual_element ell hx
  obtain ⟨t, ht⟩ := can
  obtain ⟨a, ha⟩ := (ht yTop inferInstance).surjective l
  obtain ⟨u, hu⟩ := sDuality
  obtain ⟨b, hb⟩ := (upstairs_bijective rho hu W.obj).surjective
    (t.comp (cohomologyMapBaseLinear ell Y (rhoSplit.ret W.obj) 2))
  let η := (pullbackPushforwardAdjunction rho).unit.app yTop
  have e (v : yTop ⟶ W.obj) :
      (upstairs rho u yTop (v ≫ b)).comp (cohomologyMapBaseLinear ell Y η 2) =
        t.comp (cohomologyMapBaseLinear ell Y v 2) := by
    rw [upstairs_natural, hb, LinearMap.comp_assoc, LinearMap.comp_assoc,
      ← cohomologyMapBaseLinear_comp, ← cohomologyMapBaseLinear_comp,
      Category.assoc, rhoSplit.natural,
      ← Category.assoc, rhoSplit.ret_unit]
    exact congrArg (fun f : yTop ⟶ W.obj ↦ t.comp (cohomologyMapBaseLinear ell Y f 2))
      (Category.id_comp v)
  refine ⟨a, b, fun z ↦ ?_⟩
  have h := e a
  have h0 := e 0
  change t.comp (cohomologyMapBaseLinear ell Y a 2) = l at ha
  rw [z, ha] at h
  rw [Limits.zero_comp, cohomologyMapBaseLinear_zero, LinearMap.comp_zero] at h0
  exact one_ne_zero (α := ell) (hl.symm.trans (DFunLike.congr_fun (h.symm.trans h0) x))

private local instance : Algebra F₅ ell := ZMod.algebra ell 5
private local instance : Algebra.EssFiniteType F₅ ell := _root_.Eff.Canonical.ell_essFiniteType

theorem line_comparison (W : InvertibleSheaf Y) (can : IsCanonical ell Y W) :
    Nonempty (yOmega ≅ W.obj) := by
  obtain ⟨a, b, h⟩ := detects_class W can
  have := Weight.detect W a b h
  exact ⟨omegaEvaluationIso ell yToBase ellAbsoluteDifferentialBasis ≪≫ asIso a⟩

theorem yDuality : YDuality := of_line_comparison line_comparison

end
end Surfaces.Eff.OrderFive
