/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.PureExamples
public import Surfaces.Eff.BoxCompatible

/-! # The diagonal and Picard examples from bijectivity of the double boundary -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff

open Binary Elliptic Parameters

theorem Parameters.picard_example_of_doubleComparison {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    (c : let A := marked (ZMod p) (Three p) (0 : Fin 3) 1
         let B := cusp (var (ZMod p) (Three p) (2 : Fin 3))
         ProductTrace.HasDoubleComparison A.obj B.obj) :
    PicardExample.{0} p p :=
  picard_example_of_pureTop hp (ProductTrace.HasDoubleComparison.pureTop _ _ c)

structure DoubleComparisonInputs {k : Type} [Field k] {n : ℕ} (M : Model k n) : Prop where
  canonical : CanonicalExists k
  comparison : ∀ F : EllipticCurveGeom (Spec (.of k)),
    ProductTrace.HasDoubleComparison F.toCommGrp.X M.data.obj

theorem DoubleComparisonInputs.inputs {k : Type} [Field k] {n : ℕ} {M : Model k n}
    (h : DoubleComparisonInputs M) : PureTopInputs M :=
  ⟨h.canonical, fun F ↦ (h.comparison F).pureTop _ _⟩

theorem example_8_4_of_doubleComparison
    (a : DoubleComparisonInputs quarticModel) (b : DoubleComparisonInputs cubicTwo)
    (c : DoubleComparisonInputs cubicThree) (d : DoubleComparisonInputs planeModel) :
    Realizes quarticModel (extend four (Ground 2 2)) ∧
    Realizes cubicTwo (extend three (Ground 2 1)) ∧
    Realizes cubicThree (extend six (Ground 3 1)) ∧
    Realizes planeModel (extend six (Ground 3 2)) :=
  example_8_4_of_pureTop a.inputs b.inputs c.inputs d.inputs

end Surfaces.Eff
