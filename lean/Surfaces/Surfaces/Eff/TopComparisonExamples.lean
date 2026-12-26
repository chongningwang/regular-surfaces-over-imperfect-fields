/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.ProductReduction
public import Surfaces.Eff.TopKunneth

/-! # The diagonal and Picard examples using the proved degree-zero comparison -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff

open Binary Elliptic Parameters

theorem Parameters.picard_example_of_topComparison {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    (c : let A := marked (ZMod p) (Three p) (0 : Fin 3) 1
         let B := cusp (var (ZMod p) (Three p) (2 : Fin 3))
         ProductTrace.TopComparison A.obj B.obj
           (InvertibleSheaf.trivial A.curve) (InvertibleSheaf.trivial B.curve)
           B.ample B.proper_obj) :
    PicardExample.{0} p p := by
  exact picard_example_of_kunneth hp (ProductTrace.TopComparison.comparison c)

structure TopComparisonInputs {k : Type} [Field k] {n : ℕ} (M : Model k n) : Prop where
  canonical : CanonicalExists k
  comparison : ∀ F : EllipticCurveGeom (Spec (.of k)),
    ProductTrace.TopComparison F.toCommGrp.X M.data.obj
      (InvertibleSheaf.trivial F.toCommGrp.X.left) (InvertibleSheaf.trivial M.data.curve)
      M.data.ample M.data.proper_obj

theorem TopComparisonInputs.inputs {k : Type} [Field k] {n : ℕ} {M : Model k n}
    (h : TopComparisonInputs M) : KunnethInputs M :=
  ⟨h.canonical, fun F ↦ (h.comparison F).comparison⟩

theorem example_8_4_of_topComparison
    (a : TopComparisonInputs quarticModel) (b : TopComparisonInputs cubicTwo)
    (c : TopComparisonInputs cubicThree) (d : TopComparisonInputs planeModel) :
    Realizes quarticModel (extend four (Ground 2 2)) ∧
    Realizes cubicTwo (extend three (Ground 2 1)) ∧
    Realizes cubicThree (extend six (Ground 3 1)) ∧
    Realizes planeModel (extend six (Ground 3 2)) :=
  example_8_4_of_kunneth a.inputs b.inputs c.inputs d.inputs

end Surfaces.Eff
