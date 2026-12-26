/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GenusOneAbel
public import Surfaces.Eff.HeightAlbanese

/-! # The Abel map input for rulings

The genus-one case uses the curve itself. Only the fixed bisection branch
can require an Abel map in higher genus.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

/-- The remaining Abel map input, restricted to genus at least two. -/
@[expose] def HigherGenusAbel (k : Type u) [Field k] : Prop :=
  ∀ {B : Scheme.{u}} [B.Over (Spec (.of k))] [B.IsCurveOver k],
    Function.Bijective (baseRingToGlobalSections k B) →
      2 ≤ Scheme.genus k B → Smooth (B ↘ Spec (.of k)) →
      ∃ (P : Scheme.{u}) (π : P ⟶ Spec (.of k)) (a : B ⟶ P),
        ParaAbelian k π ∧ a ≫ π = B ↘ Spec (.of k) ∧ ¬ (Set.range a).Subsingleton

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

theorem HigherGenusAbel.curveAbel (abel : HigherGenusAbel k) : CurveAbel k := by
  intro B _ _ c pos sm
  by_cases one : Scheme.genus k B = 1
  · exact genus_one_abel c one sm
  exact abel c (by omega) sm

/-- A genus-one ruling of a surface with trivial Albanese cannot be smooth. -/
theorem NegativeRuling.nonsmooth_genus_one {D : SchemeWeilDivisor X} (r : NegativeRuling k X D)
    (h : RegularSurface k X) (tr : TrivialAlbanese k X) (gen : Scheme.genus k r.B = 1) :
    ¬ Smooth (r.B ↘ Spec (.of k)) := by
  intro sm
  obtain ⟨P, π, a, pa, ha, nc⟩ := genus_one_abel (r.base_constants h) gen sm
  apply nc
  rw [← range_comp_subsingleton r.g]
  exact tr.constant pa (by rw [Category.assoc, ha]; exact r.base)

end Surfaces.Eff
