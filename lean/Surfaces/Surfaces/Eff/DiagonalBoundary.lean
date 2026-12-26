/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.BoundaryWitness
public import Surfaces.Eff.MuSplitting

/-! # Diagonal comparison from the structure sheaf calculation alone -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff

universe u
open LineFrame

open Binary Elliptic Parameters

namespace Binary.Model

variable {k : Type u} [Field k] {n : ℕ} (M : Model k n) (E : EllipticCurveGeom (Spec (.of k)))

/-- Only require the calculation when translation realizes an elliptic torsor. -/
def ChartProducts : Prop :=
  ∀ (F : EllipticCurveGeom (Spec (.of k))) (i : Mu.group k n ⟶ E.toCommGrp.X) [IsMonHom i]
    (v : E.toCommGrp.X ⟶ F.toCommGrp.X) [IsMonHom v]
    (_h : FiniteTorsor (H := Mu.group k n) (translate i) v)
    {Z : Over (Spec (.of k))} {q : E.toCommGrp.X ⊗ M.data.obj ⟶ Z}
    (g : FiniteTorsor (H := Mu.group k n)
      (PointAction.prod (H := Mu.group k n) (translate i) M.weights.action) q),
      BoundaryWitness g

theorem comparison_of_product_top [NeZero n] (p : M.ProductTop E)
    (bd : M.ChartProducts E) :
    M.ProductComparison E := by
  apply M.productComparison_of_tests E
  intro F i _ v _ h Z q g L _ hp
  have := isNoetherian_of_finiteType (E.toCommGrp.X ⊗ M.data.obj).hom
  have : IsProper E.toCommGrp.X.hom := E.proper
  have : IsIntegral E.toCommGrp.X.left := E.isIntegral_carrier
  have : IsIso E.toCommGrp.X.hom.appTop := Elliptic.constants E
  have : IsIntegral M.data.obj.left := M.regular.curve.toIsIntegral
  have := product_constants E.toCommGrp.X M.data.obj
  obtain ⟨b⟩ := (nonempty_iff _).mpr (LineBundleClass.mk_trivial (X := E.toCommGrp.X.left))
  obtain ⟨e⟩ := (nonempty_iff _).mpr (LineBundleClass.mk_trivial (X := M.data.curve))
  exact ⟨(bd F i v h g).products g M.weights p (globalBox b e), Mu.splitOn g L⟩

theorem productComparison_of_boundaries [NeZero n] (products : ProductDuality k)
    (bd : M.ChartProducts E) : M.ProductComparison E :=
  M.comparison_of_product_top E (M.top_of_products E products) bd

end Binary.Model

structure BoundaryInputs {k : Type} [Field k] {n : ℕ} [NeZero n]
    (M : Model k n) (E : EllipticCurveGeom (Spec (.of k))) : Prop where
  canonical : CanonicalExists k
  products : ProductDuality k
  charts : M.ChartProducts E

theorem BoundaryInputs.toProducts {k : Type} [Field k] {n : ℕ} [NeZero n]
    {M : Model k n} {E : EllipticCurveGeom (Spec (.of k))} (a : BoundaryInputs M E) :
    ProductInputs M E :=
  ⟨a.canonical, a.products, M.productComparison_of_boundaries E a.products a.charts⟩

/-- Example 8.4 with splitting supplied by the μₙ Reynolds operator. -/
theorem example_8_4_of_boundaries
    (a : BoundaryInputs quarticModel (extend four (Ground 2 2)))
    (b : BoundaryInputs cubicTwo (extend three (Ground 2 1)))
    (c : BoundaryInputs cubicThree (extend six (Ground 3 1)))
    (d : BoundaryInputs planeModel (extend six (Ground 3 2))) :
    Realizes quarticModel (extend four (Ground 2 2)) ∧
    Realizes cubicTwo (extend three (Ground 2 1)) ∧
    Realizes cubicThree (extend six (Ground 3 1)) ∧
    Realizes planeModel (extend six (Ground 3 2)) :=
  example_8_4_of_products ⟨a.toProducts, b.toProducts, c.toProducts, d.toProducts⟩

end Surfaces.Eff
