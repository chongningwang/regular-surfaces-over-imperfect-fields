/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DoubleBijective
public import Surfaces.Eff.BoxExamples

/-! # Applications of product duality for curves with ample lines -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff

universe u


theorem ProductTrace.productDuality_of_ample {k : Type u} [Field k]
    (ample : ∀ {A : Over (Spec (.of k))} [IsIntegral A.left] {K : InvertibleSheaf A.left},
      TopLine 1 A K → HasAmpleLine A.left) :
    ProductDuality k := by
  intro A B _ _ K L ka kb
  exact ProductTrace.of_ample (ample ka) (ample kb) ka kb

open Binary Elliptic Parameters

theorem Parameters.picard_example_unconditional {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) :
    PicardExample.{0} p p := by
  apply picard_example_of_doubleComparison hp
  let A := marked (ZMod p) (Three p) (0 : Fin 3) 1
  let B := cusp (var (ZMod p) (Three p) (2 : Fin 3))
  have ha : A.Parameters := marked_regular (ZMod p) (Three p) (by decide : (0 : Fin 3) ≠ 1)
  have hb : B.Parameters := cusp_regular (ZMod p) (Three p) (2 : Fin 3)
  have : IsIntegral A.obj.left := ha.curve.toIsIntegral
  have : IsIntegral B.obj.left := hb.curve.toIsIntegral
  exact ProductTrace.hasDoubleComparison A.ample B.ample ha.top hb.top

theorem DoubleComparisonInputs.of_canonical {k : Type} [Field k] {n : ℕ} (M : Model k n)
    (h : CanonicalExists k) : DoubleComparisonInputs M := by
  refine ⟨h, fun F ↦ ?_⟩
  have : IsIntegral F.toCommGrp.X.left := F.isIntegral_carrier
  have : IsIntegral M.data.obj.left := M.regular.curve.toIsIntegral
  exact ProductTrace.hasDoubleComparison (Elliptic.ample F) M.data.ample
    (Elliptic.top F) M.regular.top

theorem example_8_4_of_canonical
    (a : CanonicalExists (Ground 2 2)) (b : CanonicalExists (Ground 2 1))
    (c : CanonicalExists (Ground 3 1)) (d : CanonicalExists (Ground 3 2)) :
    Realizes quarticModel (extend four (Ground 2 2)) ∧
    Realizes cubicTwo (extend three (Ground 2 1)) ∧
    Realizes cubicThree (extend six (Ground 3 1)) ∧
    Realizes planeModel (extend six (Ground 3 2)) :=
  example_8_4_of_doubleComparison (.of_canonical _ a) (.of_canonical _ b)
    (.of_canonical _ c) (.of_canonical _ d)

end Surfaces.Eff
