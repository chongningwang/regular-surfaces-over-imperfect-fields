/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NonzeroProduct
public import Surfaces.Eff.EllipticCover

/-! # The diagonal character from a nonzero product of two connecting classes -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff

universe u
open LineFrame

open Binary Elliptic Parameters

open TauCeti.AlgebraicGeometry.LineBundleClass (mk_eq_mk_iff mk_trivial)

theorem framed_nonzero {k : Type u} [Field k] {Y : Over (Spec (.of k))}
    [Nonempty Y.left] {K : InvertibleSheaf Y.left} (h : TopLine 2 Y K)
    (b : LineFrame K (𝟙 Y.left)) : ∃ z : Cohomology (𝟙_ Y.left.Modules) 2, z ≠ 0 := by
  obtain ⟨z, hz⟩ := top_nonzero h
  obtain ⟨i⟩ := mk_eq_mk_iff.mp (((nonempty_iff K).mp ⟨b⟩).trans mk_trivial.symm)
  let j := i ≪≫ InvertibleSheaf.trivialObjIsoUnit Y.left
  exact ⟨_, (iso_class_ne j z).mpr hz⟩

namespace Binary.Model

variable {k : Type u} [Field k] {n : ℕ} [NeZero n] (M : Model k n)

omit [NeZero n] in
theorem product_top (products : ProductDuality k) (F : EllipticCurveGeom (Spec (.of k))) :
    TopLine 2 (F.toCommGrp.X ⊗ M.data.obj) (exterior F.toCommGrp.X M.data.obj
      (InvertibleSheaf.trivial F.toCommGrp.X.left) (InvertibleSheaf.trivial M.data.curve)) := by
  exact M.top_of_products F products

theorem chartProducts_of_top (E : EllipticCurveGeom (Spec (.of k)))
    (top : ∀ F, M.ProductTop F) :
    M.ChartProducts E := by
  intro F i _ v _ h Z q g
  have : IsProper (E.toCommGrp.X ⊗ M.data.obj).hom := (top E).1
  have := isNoetherian_of_finiteType (E.toCommGrp.X ⊗ M.data.obj).hom
  have : Nonempty M.data.obj.left := by
    have := M.regular.curve
    exact inferInstanceAs (Nonempty M.data.curve)
  have : Surjective M.data.obj.hom := ⟨Function.surjective_to_subsingleton _⟩
  have sur : Surjective (fst F.toCommGrp.X M.data.obj).left := by
    rw [Over.fst_left]
    infer_instance
  have : Nonempty (F.toCommGrp.X ⊗ M.data.obj).left := by
    have : IsIntegral F.toCommGrp.X.left := F.isIntegral_carrier
    obtain ⟨x, _⟩ := sur.surj (Classical.arbitrary F.toCommGrp.X.left)
    exact ⟨x⟩
  obtain ⟨b⟩ := (nonempty_iff _).mpr (mk_trivial (X := F.toCommGrp.X.left))
  obtain ⟨e⟩ := (nonempty_iff _).mpr (mk_trivial (X := M.data.curve))
  obtain ⟨z, nz⟩ := framed_nonzero (top F) (globalBox b e)
  obtain ⟨A, B, ha, hb, hc, eq⟩ := Elliptic.cover F
  obtain ⟨P, rfl⟩ := product_span F.toCommGrp.X M.data A B ha hb hc eq z
  refine ⟨_, P.nonzero_pull h q nz, ?_⟩
  let s := fst (Mu.group k n) (E.toCommGrp.X ⊗ M.data.obj)
  let x := snd (Mu.group k n) (E.toCommGrp.X ⊗ M.data.obj)
  apply P.test_weight _ _ q _ x M.weights s _ _ (g.left s x)
  · rw [← Category.assoc, PointAction.prod_fst, h.invariant, Category.assoc]
  · exact PointAction.prod_snd _ _

theorem chartProducts (E : EllipticCurveGeom (Spec (.of k))) (products : ProductDuality k) :
    M.ChartProducts E :=
  M.chartProducts_of_top E fun F ↦ M.top_of_products F products

/-- Exterior compatibility for the canonical torsor actions, including wild orders. -/
theorem productComparison (E : EllipticCurveGeom (Spec (.of k))) (products : ProductDuality k) :
    M.ProductComparison E :=
  M.productComparison_of_boundaries E products (M.chartProducts E products)

end Binary.Model

/-- The two remaining existence and duality hypotheses for each ground field. -/
structure DiagonalGeometry (k : Type) [Field k] : Prop where
  canonical : CanonicalExists k
  products : ProductDuality k

theorem DiagonalGeometry.inputs {k : Type} [Field k] {n : ℕ} [NeZero n]
    {M : Model k n} {E : EllipticCurveGeom (Spec (.of k))} (h : DiagonalGeometry k) :
    ProductInputs M E :=
  ⟨h.canonical, h.products, M.productComparison E h.products⟩

/-- Example 8.4 without any action, compatibility or cohomology-weight assumptions. -/
theorem example_8_4_of_duality
    (a : DiagonalGeometry (Ground 2 2)) (b : DiagonalGeometry (Ground 2 1))
    (c : DiagonalGeometry (Ground 3 1)) (d : DiagonalGeometry (Ground 3 2)) :
    Realizes quarticModel (extend four (Ground 2 2)) ∧
    Realizes cubicTwo (extend three (Ground 2 1)) ∧
    Realizes cubicThree (extend six (Ground 3 1)) ∧
    Realizes planeModel (extend six (Ground 3 2)) :=
  example_8_4_of_products ⟨a.inputs, b.inputs, c.inputs, d.inputs⟩

theorem diagonal_witnesses_of_duality
    (a : DiagonalGeometry (Ground 2 2)) (b : DiagonalGeometry (Ground 2 1))
    (c : DiagonalGeometry (Ground 3 1)) (d : DiagonalGeometry (Ground 3 2)) :
    ExampleB.{0} 2 4 ∧ ExampleB.{0} 2 3 ∧ ExampleB.{0} 3 2 ∧ ExampleB.{0} 3 3 := by
  obtain ⟨x, y, z, t⟩ := example_8_4_of_duality a b c d
  exact ⟨x.exampleB 2, y.exampleB 2, z.exampleB 3, t.exampleB 3⟩

end Surfaces.Eff
