/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowdownAlbanese
public import Surfaces.Eff.PositiveAlbanese

/-! # Deriving the negative ruling alternative

Run the program using an effective multiple of the ample test class.
At the rank-one endpoint, triviality of the Albanese pulls back through
the full contraction sequence.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {K H : SchemeWeilDivisor X} {p : ℕ} [Fact p.Prime]

theorem test_of_ample (h : RegularSurface k X) (amp : (h.line H).IsAmple)
    (neg : h.pairing K H < 0) : ∃ D, NegativeTest h K D := by
  have := h.integral
  have := h.proper
  obtain ⟨n, hn, L, eq, s, hx, -⟩ := amp.exists_isAffineOpen_nonvanishingLocus (genericPoint X)
  have hs : s ≠ 0 := by
    rintro rfl
    rw [Scheme.Modules.nonvanishingLocus_zero] at hx
    exact hx
  obtain ⟨D, eff, rep⟩ := h.divisor_of_nonzero L s hs
  have line := rep.trans (eq.trans (line_nsmul h H n).symm)
  have test (B : SchemeWeilDivisor X) : h.pairing B D = n * h.pairing B H := by
    rw [h.pairing_comm, h.pairing_congr line, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul,
      h.pairing_comm]
  have pos := Int.natCast_pos.mpr hn
  exact ⟨D, eff, fun i ↦ by
    rw [row, test]
    exact mul_pos pos (ample_rows h amp i), by
      rw [test]
      exact mul_neg_of_pos_of_neg pos neg⟩

theorem SurfaceInputs.alternative (th : SurfaceInputs.{u} p)
    (F : Type u) [Field F] [CharP F p] : NegativeAlternative F := by
  intro S _ s Ω D A dual eq amp neg
  obtain ⟨H, test⟩ := test_of_ample s amp neg
  let M : Model F := ⟨S, inferInstance, s, D, s.serreTheory dual eq⟩
  rcases surface_program (th.geometry F).program (A := M) ⟨Ω, dual, eq⟩ test with
    r | ⟨Z, run, pt⟩
  · exact .inr r
  exact .inl (run.trivial (pt.trivial th))

end Surfaces.Eff
