/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.LocalDuality
import OrderFive.RationalSplit
import OrderFive.EulerProjection
import Surfaces.Eff.TwistedCover

/-! # Finite duality for the second quotient -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory
open Red61.Fields Red61.Contraction Eff Surfaces.Red

namespace Surfaces.Eff.OrderFive

noncomputable section

set_option maxRecDepth 4096 in
def projection : QuotientTrace.Projection rho :=
  ⟨generic, project, project_one, project_scalar, regular⟩

def rhoSplit : QuotientTrace.Split rho := projection.split

theorem flat : Flat rho := by
  have : TauCeti.AlgebraicGeometry.IsRegular S := ⟨s_stalk_regular⟩
  have : TauCeti.AlgebraicGeometry.IsRegular Y := ⟨y_stalk_regular⟩
  exact Twist.flat_of_regular rho rho_homeomorph

local instance : S.Over (Spec (.of ell)) := ⟨sToBase⟩
local instance : Y.Over (Spec (.of ell)) := ⟨yToBase⟩

/-- Only top duality for the structure sheaf of the covering surface is needed upstairs. -/
def SDuality : Prop := DualizingAt ell S 2 (𝟙_ S.Modules)

theorem line (h : SDuality) : ∃ W : InvertibleSheaf Y, IsCanonical ell Y W := by
  have : rho.IsOver (Spec (.of ell)) := ⟨rho_over_ell⟩
  have := Scheme.IsSeparated.of_isSeparated yToBase
  have := flat
  have : LocallyOfFinitePresentation rho :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact rhoSplit.line (k := ell) (n := 2) h

theorem of_comparison (h : SDuality)
    (cmp : ∀ W : InvertibleSheaf Y, IsCanonical ell Y W → Nonempty (yOmega ≅ W.obj)) :
    YDuality := by
  obtain ⟨W,can⟩ := line h
  obtain ⟨e⟩ := cmp W can
  exact ⟨(SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso e.symm
    (inferInstanceAs W.obj.IsFinitePresentation),
    (show DualizingAt ell Y 2 W.obj from can).iso e⟩

end
end Surfaces.Eff.OrderFive
