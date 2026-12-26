/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.ProductKunneth
public import Surfaces.Eff.ProductWitness
public import Surfaces.Eff.CuspExample

/-! # Product duality and the examples from Künneth comparisons -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff

universe u

theorem ProductTrace.productDuality_of_kunneth {k : Type u} [Field k]
    (ample : ∀ {A : Over (Spec (.of k))} [IsIntegral A.left] {K : InvertibleSheaf A.left},
      TopLine 1 A K → HasAmpleLine A.left)
    (compare : ∀ {A B : Over (Spec (.of k))} [IsIntegral A.left] [IsIntegral B.left]
      {K : InvertibleSheaf A.left} {L : InvertibleSheaf B.left},
      TopLine 1 A K → TopLine 1 B L → ProductTrace.Comparison A B K L) :
    ProductDuality k := by
  intro A B _ _ K L ka kb
  exact ProductTrace.of_kunneth (ample ka) (ample kb) ka kb (compare ka kb)

open Binary Elliptic Parameters

/-- The two concrete cusp factors already have ample lines. -/
theorem cusp_example_of_kunneth {k : Type u} [Field k] {p : ℕ} [CharP k p]
    [Fact p.Prime] (hp : p = 2 ∨ p = 3) {a b : k}
    (ha : (cusp a).Parameters) (hb : (cusp b).Parameters)
    (c : ProductTrace.Comparison (cusp a).obj (cusp b).obj
      (InvertibleSheaf.trivial (cusp a).curve) (InvertibleSheaf.trivial (cusp b).curve))
    (r : SurfaceOver ((cusp a).obj ⊗ (cusp b).obj))
    (s t : k) (e : t ^ 2 = s ^ 3 + a) :
    PicardWitness ((cusp a).obj ⊗ (cusp b).obj) p := by
  have : IsIntegral (cusp a).obj.left := ha.curve.toIsIntegral
  have : IsIntegral (cusp b).obj.left := hb.curve.toIsIntegral
  exact cusp_example_of_top hp ha (ProductTrace.of_kunneth
    (cusp a).ample (cusp b).ample ha.top hb.top c) r s t e

/-- One comparison on the explicit rational function field suffices for each prime. -/
theorem Parameters.picard_example_of_kunneth {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    (c : let A := marked (ZMod p) (Three p) (0 : Fin 3) 1
         let B := cusp (var (ZMod p) (Three p) (2 : Fin 3))
         ProductTrace.Comparison A.obj B.obj
           (InvertibleSheaf.trivial A.curve) (InvertibleSheaf.trivial B.curve)) :
    PicardExample.{0} p p := by
  have h : (0 : Fin 3) ≠ 1 := by decide
  exact (cusp_example_of_kunneth hp (marked_regular (ZMod p) (Three p) h)
    (cusp_regular (ZMod p) (Three p) (2 : Fin 3)) c
    (surface (ZMod p) (Three p) h (l := (2 : Fin 3)) (by decide) (by decide))
    (var (ZMod p) (Three p) (0 : Fin 3)) (var (ZMod p) (Three p) (1 : Fin 3))
    (by ring)).example_of

/-- The elliptic factor varies because the proof passes to its quotient. -/
structure KunnethInputs {k : Type} [Field k] {n : ℕ} (M : Model k n) : Prop where
  canonical : CanonicalExists k
  comparison : ∀ F : EllipticCurveGeom (Spec (.of k)),
    ProductTrace.Comparison F.toCommGrp.X M.data.obj
      (InvertibleSheaf.trivial F.toCommGrp.X.left) (InvertibleSheaf.trivial M.data.curve)

theorem KunnethInputs.data {k : Type} [Field k] {n : ℕ} [NeZero n] {M : Model k n}
    {E : EllipticCurveGeom (Spec (.of k))} (h : KunnethInputs M) : OrderData M E := by
  have top : ∀ F, M.ProductTop F := by
    intro F
    have : IsIntegral F.toCommGrp.X.left := F.isIntegral_carrier
    have : IsIntegral M.data.obj.left := M.regular.curve.toIsIntegral
    exact ProductTrace.of_kunneth (Elliptic.ample F) M.data.ample
      (Elliptic.top F) M.regular.top (h.comparison F)
  exact ⟨h.canonical, M.order_of_product_top E (top E)
    (M.comparison_of_product_top E (top E) (M.chartProducts_of_top E top))⟩

theorem example_8_4_of_kunneth
    (a : KunnethInputs quarticModel) (b : KunnethInputs cubicTwo)
    (c : KunnethInputs cubicThree) (d : KunnethInputs planeModel) :
    Realizes quarticModel (extend four (Ground 2 2)) ∧
    Realizes cubicTwo (extend three (Ground 2 1)) ∧
    Realizes cubicThree (extend six (Ground 3 1)) ∧
    Realizes planeModel (extend six (Ground 3 2)) :=
  realize_rows a.data b.data c.data d.data

end Surfaces.Eff
