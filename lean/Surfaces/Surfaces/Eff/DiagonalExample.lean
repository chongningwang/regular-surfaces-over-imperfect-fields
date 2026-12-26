/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DiagonalGeometry
public import Surfaces.Eff.DiagonalReduced
public import Surfaces.Eff.DiagonalTrace
public import Surfaces.Eff.ConnectedKernels
public import Surfaces.Eff.EtaleKernels
public import Surfaces.Eff.Optimal

/-! # Four diagonal surfaces of exact canonical order -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

open Elliptic

namespace Binary

variable {k : Type} [Field k] {n : ℕ} [NeZero n]

/-- The quotient presentation, its elliptic projection, and all the Case B
properties for the specified curve and elliptic factor. -/
@[expose] def Realizes (M : Model k n) (E : EllipticCurveGeom (Spec (.of k))) : Prop :=
  ∃ (F : EllipticCurveGeom (Spec (.of k)))
    (i : Mu.group k n ⟶ E.toCommGrp.X) (_ : IsMonHom i)
    (v : E.toCommGrp.X ⟶ F.toCommGrp.X) (_ : IsMonHom v)
    (Z : Over (Spec (.of k))) (q : E.toCommGrp.X ⊗ M.data.obj ⟶ Z)
    (f : Z ⟶ F.toCommGrp.X) (L : InvertibleSheaf Z.left),
    let _ : Z.left.Over (Spec (.of k)) := ⟨Z.hom⟩
    IsPullback i (toUnit _) v η[F.toCommGrp.X] ∧
    FiniteTorsor (H := Mu.group k n) (translate i) v ∧
    FiniteTorsor (H := Mu.group k n)
      (PointAction.prod (H := Mu.group k n) (translate i) M.weights.action) q ∧
    IsPullback q.left (fst E.toCommGrp.X M.data.obj).left f.left v.left ∧
    Surjective f.left ∧ GeometricallyReduced Z.hom ∧
    RegularSurface k Z.left ∧ IsCanonical k Z.left L ∧
      NumTrivial k Z.left (LineBundleClass.mk L) ∧
      ¬ GeomNormal k Z.left ∧ ¬ TrivialAlbanese k Z.left ∧ orderOf (LineBundleClass.mk L) = n

/-- The geometry only uses canonical existence and the order on this quotient. -/
structure OrderData (M : Model k n) (E : EllipticCurveGeom (Spec (.of k))) : Prop where
  canonical : CanonicalExists k
  order : ∀
    (F : EllipticCurveGeom (Spec (.of k))) (i : Mu.group k n ⟶ E.toCommGrp.X)
    [IsMonHom i] (v : E.toCommGrp.X ⟶ F.toCommGrp.X) [IsMonHom v]
    (_h : FiniteTorsor (H := Mu.group k n) (translate i) v)
    {Z : Over (Spec (.of k))} {q : E.toCommGrp.X ⊗ M.data.obj ⟶ Z}
    (_g : FiniteTorsor (H := Mu.group k n)
      (PointAction.prod (H := Mu.group k n) (translate i) M.weights.action) q)
    {L : InvertibleSheaf Z.left} (_z : TopLine 2 Z L), orderOf (LineBundleClass.mk L) = n

theorem OrderData.ofDuality (M : Model k n) (E : EllipticCurveGeom (Spec (.of k)))
    (D : DiagonalDuality k) : OrderData M E where
  canonical := D.canonical
  order := fun _ i _ _ _ _ _ _ g _ z ↦ M.canonical_order E i D g z

structure ProductInputs (M : Model k n) (E : EllipticCurveGeom (Spec (.of k))) : Prop where
  canonical : CanonicalExists k
  products : ProductDuality k
  compatible : M.ProductComparison E

theorem ProductInputs.data {M : Model k n} {E : EllipticCurveGeom (Spec (.of k))}
    (h : ProductInputs M E) : OrderData M E :=
  ⟨h.canonical, M.order_of_product E h.products h.compatible⟩

theorem Model.realizes_of_order (M : Model k n) (E : EllipticCurveGeom (Spec (.of k)))
    (full : M.data.Full n M.weights.wx M.weights.wy)
    (D : OrderData M E) (ker : HasKernel E n) : Realizes M E := by
  obtain ⟨F, i, _, v, _, sq, fin, fl, sur⟩ := ker
  have h := kernel_torsor (H := Mu.group k n) i v sq fin fl sur
  have : IsProper E.toCommGrp.X.hom := E.proper
  have : IsProper F.toCommGrp.X.hom := F.proper
  have : Smooth E.toCommGrp.X.hom := SmoothOfRelativeDimension.smooth 1 E.structureMap
  have : Smooth F.toCommGrp.X.hom := SmoothOfRelativeDimension.smooth 1 F.structureMap
  have : IsIntegral E.toCommGrp.X.left := E.isIntegral_carrier
  have : GeometricallyIntegral F.toCommGrp.X.hom := F.geometricallyIntegral_structureMap
  have : IsIso E.toCommGrp.X.hom.appTop := Elliptic.constants E
  obtain ⟨Z, q, f, r, g, w⟩ := M.surface h (Elliptic.dimension E)
    (Elliptic.ample E) (Elliptic.ample F)
  let _ : Z.left.Over (Spec (.of k)) := ⟨Z.hom⟩
  change RegularSurface k Z.left at r
  obtain ⟨L, can⟩ := D.canonical r
  have ord := D.order F i v h g (L := L) ⟨r.proper, r.dimension, can⟩
  have : IsProper (Z.left ↘ Spec (.of k)) := r.proper
  have num := torsion_numTrivial (k := k) (X := Z.left)
    (show 0 < orderOf (LineBundleClass.mk L) by rw [ord]; exact NeZero.pos _)
    (pow_orderOf_eq_one _)
  have : IsProper Z.hom := r.proper
  have surj := Model.projection_surjective (M := M) h w
  exact ⟨F, i, inferInstance, v, inferInstance, Z, q, f, L, sq, h, g, w, surj,
    Model.reduced (M := M) g full, r, can, num,
    Model.nonnormal (M := M) h g w (Elliptic.dimension F) r,
    Model.nontrivial surj (weierstrass_para F) (Elliptic.dimension F), ord⟩

theorem Model.realizes (M : Model k n) (E : EllipticCurveGeom (Spec (.of k)))
    (full : M.data.Full n M.weights.wx M.weights.wy)
    (D : DiagonalDuality k) (ker : HasKernel E n) : Realizes M E :=
  M.realizes_of_order E full (.ofDuality M E D) ker

omit [NeZero n] in
theorem Realizes.exampleB {M : Model k n} {E : EllipticCurveGeom (Spec (.of k))}
    (r : Realizes M E) (p : ℕ) [CharP k p] : ExampleB.{0} p n := by
  obtain ⟨_, _, _, _, _, Z, _, _, L, _, _, _, _, _, _, h, can, num, nn, nt, ord⟩ := r
  exact ⟨k, inferInstance, inferInstance, Z.left, ⟨Z.hom⟩, L, h, can, num, nn, nt, ord⟩

end Binary

open Parameters Binary

/-- Duality and adjunction data over the four parameter fields. -/
structure DiagonalInputs where
  quartic : DiagonalDuality (Ground 2 2)
  cubic₂ : DiagonalDuality (Ground 2 1)
  cubic₃ : DiagonalDuality (Ground 3 1)
  plane : DiagonalDuality (Ground 3 2)

structure DiagonalProductInputs : Prop where
  quartic : ProductInputs quarticModel (extend four (Ground 2 2))
  cubic₂ : ProductInputs cubicTwo (extend three (Ground 2 1))
  cubic₃ : ProductInputs cubicThree (extend six (Ground 3 1))
  plane : ProductInputs planeModel (extend six (Ground 3 2))

theorem realize_rows
    (quartic : OrderData quarticModel (extend four (Ground 2 2)))
    (cubic₂ : OrderData cubicTwo (extend three (Ground 2 1)))
    (cubic₃ : OrderData cubicThree (extend six (Ground 3 1)))
    (plane : OrderData planeModel (extend six (Ground 3 2))) :
    Realizes quarticModel (extend four (Ground 2 2)) ∧
    Realizes cubicTwo (extend three (Ground 2 1)) ∧
    Realizes cubicThree (extend six (Ground 3 1)) ∧
    Realizes planeModel (extend six (Ground 3 2)) := by
  refine ⟨quarticModel.realizes_of_order _ ?_ quartic ?_, cubicTwo.realizes_of_order _ ?_ cubic₂ ?_,
    cubicThree.realizes_of_order _ ?_ cubic₃ ?_, planeModel.realizes_of_order _ ?_ plane ?_⟩
  · exact ⟨Parameters.ne (ZMod 2) _ (0 : Fin 2), by decide, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact kernel_four _
  · exact ⟨one_ne_zero, by decide, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact kernel_three _
  · exact ⟨one_ne_zero, by decide, .inr ⟨rfl, rfl, rfl⟩⟩
  · exact kernel_two _
  · exact ⟨div_ne_zero (neg_ne_zero.mpr (Parameters.ne (ZMod 3) _ (0 : Fin 2)))
      (Parameters.ne (ZMod 3) _ (1 : Fin 2)), by decide, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact kernel_inf _

/-- Example 8.4, with the fields, curves, actions and Weierstrass equations
of the four rows retained in the statement. -/
theorem example_8_4 (h : DiagonalInputs) :
    Realizes quarticModel (extend four (Ground 2 2)) ∧
    Realizes cubicTwo (extend three (Ground 2 1)) ∧
    Realizes cubicThree (extend six (Ground 3 1)) ∧
    Realizes planeModel (extend six (Ground 3 2)) :=
  realize_rows (.ofDuality _ _ h.quartic) (.ofDuality _ _ h.cubic₂)
    (.ofDuality _ _ h.cubic₃) (.ofDuality _ _ h.plane)

/-- Example 8.4 via the torsor and Čech actions, assuming product compatibility. -/
theorem example_8_4_of_products (h : DiagonalProductInputs) :
    Realizes quarticModel (extend four (Ground 2 2)) ∧
    Realizes cubicTwo (extend three (Ground 2 1)) ∧
    Realizes cubicThree (extend six (Ground 3 1)) ∧
    Realizes planeModel (extend six (Ground 3 2)) :=
  realize_rows h.quartic.data h.cubic₂.data h.cubic₃.data h.plane.data

theorem diagonal_witnesses (h : DiagonalInputs) :
    ExampleB.{0} 2 4 ∧ ExampleB.{0} 2 3 ∧ ExampleB.{0} 3 2 ∧ ExampleB.{0} 3 3 := by
  obtain ⟨a, b, c, d⟩ := example_8_4 h
  exact ⟨a.exampleB 2, b.exampleB 2, c.exampleB 3, d.exampleB 3⟩

theorem diagonal_exponents (h : DiagonalInputs)
    (two : SurfaceInputs.{0} 2) (three : SurfaceInputs.{0} 3) (n : ℕ) :
    (CaseBExponent.{0} 2 n ↔ 12 ∣ n) ∧ (CaseBExponent.{0} 3 n ↔ 6 ∣ n) := by
  obtain ⟨a, b, c, d⟩ := diagonal_witnesses h
  exact ⟨caseB_two_iff two a b, caseB_three_iff three c d⟩

theorem diagonal_canonical_away (h : DiagonalInputs) (th : UniformInputs.{0}) (n : ℕ) :
    CanonicalExponent.{0} (· ≠ 5) n ↔ 12 ∣ n := by
  obtain ⟨a, b, _⟩ := diagonal_witnesses h
  exact canonical_away_iff th a b

end Surfaces.Eff
