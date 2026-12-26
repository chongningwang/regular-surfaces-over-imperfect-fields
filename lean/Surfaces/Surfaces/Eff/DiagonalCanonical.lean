/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveAmple
public import Surfaces.Eff.QuotientLine

/-! # The four diagonal quotients with canonical lines obtained by descent -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u


open CartesianMonoidalCategory Binary Elliptic Parameters
open scoped CategoryTheory.MonObj

/-- Construct the canonical line on this particular quotient using the upstairs trace. -/
theorem Binary.Model.realizes_unconditional {k : Type} [Field k] {n : ℕ} [NeZero n]
    (M : Model k n) (E : EllipticCurveGeom (Spec (.of k)))
    (full : M.data.Full n M.weights.wx M.weights.wy)
    (ker : HasKernel E n) : Realizes M E := by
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
  have : IsIntegral Z.left := r.integral
  have : IsProper Z.hom := r.proper
  obtain ⟨L, top⟩ := QuotientTrace.mu_line g (M.product_top (productDuality k) E)
    (exterior_trivial E.toCommGrp.X M.data.obj) r.dimension
  have can : IsCanonical k Z.left L := top.2.2
  have ord := M.order_of_product E (productDuality k) (M.productComparison E (productDuality k))
    F i v h g top
  have : IsProper (Z.left ↘ Spec (.of k)) := r.proper
  have num := torsion_numTrivial (k := k) (X := Z.left)
    (show 0 < orderOf (LineBundleClass.mk L) by rw [ord]; exact NeZero.pos _)
    (pow_orderOf_eq_one _)
  have surj := Model.projection_surjective (M := M) h w
  exact ⟨F, i, inferInstance, v, inferInstance, Z, q, f, L, sq, h, g, w, surj,
    Model.reduced (M := M) g full, r, can, num,
    Model.nonnormal (M := M) h g w (Elliptic.dimension F) r,
    Model.nontrivial surj (weierstrass_para F) (Elliptic.dimension F), ord⟩

/-- Example 8.4, including all four quotient presentations, without external hypotheses. -/
theorem example_8_4_unconditional :
    Realizes quarticModel (extend four (Ground 2 2)) ∧
    Realizes cubicTwo (extend three (Ground 2 1)) ∧
    Realizes cubicThree (extend six (Ground 3 1)) ∧
    Realizes planeModel (extend six (Ground 3 2)) := by
  refine ⟨quarticModel.realizes_unconditional _ ?_ ?_,
    cubicTwo.realizes_unconditional _ ?_ ?_,
    cubicThree.realizes_unconditional _ ?_ ?_, planeModel.realizes_unconditional _ ?_ ?_⟩
  · exact ⟨Parameters.ne (ZMod 2) _ (0 : Fin 2), by decide, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact kernel_four _
  · exact ⟨one_ne_zero, by decide, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact kernel_three _
  · exact ⟨one_ne_zero, by decide, .inr ⟨rfl, rfl, rfl⟩⟩
  · exact kernel_two _
  · exact ⟨div_ne_zero (neg_ne_zero.mpr (Parameters.ne (ZMod 3) _ (0 : Fin 2)))
      (Parameters.ne (ZMod 3) _ (1 : Fin 2)), by decide, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact kernel_inf _

theorem diagonal_witnesses_unconditional :
    ExampleB.{0} 2 4 ∧ ExampleB.{0} 2 3 ∧ ExampleB.{0} 3 2 ∧ ExampleB.{0} 3 3 := by
  obtain ⟨a, b, c, d⟩ := example_8_4_unconditional
  exact ⟨a.exampleB 2, b.exampleB 2, c.exampleB 3, d.exampleB 3⟩

theorem diagonal_exponents_of_surface_inputs
    (two : SurfaceInputs.{0} 2) (three : SurfaceInputs.{0} 3) (n : ℕ) :
    (CaseBExponent.{0} 2 n ↔ 12 ∣ n) ∧ (CaseBExponent.{0} 3 n ↔ 6 ∣ n) := by
  obtain ⟨a, b, c, d⟩ := diagonal_witnesses_unconditional
  exact ⟨caseB_two_iff two a b, caseB_three_iff three c d⟩

theorem diagonal_canonical_away_of_uniform_inputs
    (th : UniformInputs.{0}) (n : ℕ) :
    CanonicalExponent.{0} (· ≠ 5) n ↔ 12 ∣ n := by
  obtain ⟨a, b, _⟩ := diagonal_witnesses_unconditional
  exact canonical_away_iff th a b

end Surfaces.Eff
