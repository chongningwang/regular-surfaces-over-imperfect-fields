/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ScaleCenters

/-! # The four regular curves and their fixed geometric points
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

noncomputable section

namespace Parameters

open Binary

abbrev Ground (p d : ℕ) [Fact p.Prime] := FieldOf (ZMod p) (Fin d)

@[expose] def quarticModel : Model (Ground 2 2) 4 where
  data := quartic (var (ZMod 2) _ (0 : Fin 2)) (var (ZMod 2) _ (1 : Fin 2))
  regular := quartic_regular (ZMod 2) _ (by decide)
  weights := scaleX _
  center := centerX _ _ (inferInstance : CharP (Ground 2 2) 2) (by change 1 < 4; decide)

@[expose] def cubicTwo : Model (Ground 2 1) 3 where
  data := cusp (var (ZMod 2) _ (0 : Fin 1))
  regular := cusp_regular (ZMod 2) _ _
  weights := scaleX _
  center := centerX _ _ (inferInstance : CharP (Ground 2 1) 2) (by change 1 < 3; decide)

@[expose] def cubicThree : Model (Ground 3 1) 2 where
  data := cusp (var (ZMod 3) _ (0 : Fin 1))
  regular := cusp_regular (ZMod 3) _ _
  weights := scaleY _
  center := cusp_centerY _ _

@[expose] def planeModel : Model (Ground 3 2) 3 where
  data := diagonalPlane (var (ZMod 3) _ (0 : Fin 2)) (var (ZMod 3) _ (1 : Fin 2))
  regular := diagonalPlane_parameters (ne (ZMod 3) _ _)
    (deriv (ZMod 3) _ (0 : Fin 2)) (deriv (ZMod 3) _ (1 : Fin 2))
    (deriv_same _ _ _) (deriv_other _ _ (by decide)) (deriv_other _ _ (by decide))
    (deriv_same _ _ _)
  weights := scaleX _
  center := centerX _ _ (inferInstance : CharP (Ground 3 2) 3) (by change 1 < 3; decide)

end Parameters

end

end Surfaces.Eff
