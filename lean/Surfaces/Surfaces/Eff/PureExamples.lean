/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.ProductReduction
public import Surfaces.Eff.PureTop

/-! # The diagonal and Picard examples using exterior products of sections -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff

open Binary Elliptic Parameters

theorem Parameters.picard_example_of_pureTop {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    (c : let A := marked (ZMod p) (Three p) (0 : Fin 3) 1
         let B := cusp (var (ZMod p) (Three p) (2 : Fin 3))
         ProductTrace.PureTop A.obj B.obj
           (InvertibleSheaf.trivial A.curve) (InvertibleSheaf.trivial B.curve)) :
    PicardExample.{0} p p := by
  let A := marked (ZMod p) (Three p) (0 : Fin 3) 1
  let B := cusp (var (ZMod p) (Three p) (2 : Fin 3))
  exact picard_example_of_kunneth hp
    (ProductTrace.PureTop.comparison c A.ample B.ample A.proper_obj B.proper_obj)

structure PureTopInputs {k : Type} [Field k] {n : ℕ} (M : Model k n) : Prop where
  canonical : CanonicalExists k
  comparison : ∀ F : EllipticCurveGeom (Spec (.of k)),
    ProductTrace.PureTop F.toCommGrp.X M.data.obj
      (InvertibleSheaf.trivial F.toCommGrp.X.left) (InvertibleSheaf.trivial M.data.curve)

theorem PureTopInputs.inputs {k : Type} [Field k] {n : ℕ} {M : Model k n}
    (h : PureTopInputs M) : KunnethInputs M :=
  ⟨h.canonical, fun F ↦ (h.comparison F).comparison (Elliptic.ample F)
    M.data.ample (Elliptic.top F).1 M.data.proper_obj⟩

theorem example_8_4_of_pureTop
    (a : PureTopInputs quarticModel) (b : PureTopInputs cubicTwo)
    (c : PureTopInputs cubicThree) (d : PureTopInputs planeModel) :
    Realizes quarticModel (extend four (Ground 2 2)) ∧
    Realizes cubicTwo (extend three (Ground 2 1)) ∧
    Realizes cubicThree (extend six (Ground 3 1)) ∧
    Realizes planeModel (extend six (Ground 3 2)) :=
  example_8_4_of_kunneth a.inputs b.inputs c.inputs d.inputs

end Surfaces.Eff
