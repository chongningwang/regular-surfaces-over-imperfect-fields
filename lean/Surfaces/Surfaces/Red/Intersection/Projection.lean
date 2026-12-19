/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Surface

/-! # Relating the divisor pairing to restriction of line bundles -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red

universe u

namespace RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X)

/-- The class associated to a Weil divisor by taking the tensor product of the
invertible sheaves of its prime components with their signed multiplicities. -/
@[expose] def line (D : SchemeWeilDivisor X) : LineBundleClass X :=
  ∏ j ∈ D.support, ((LineBundleClass.mk (h.cartier j).toInvertibleSheaf)⁻¹) ^ D j

/-- Use the ground field of X on its closed prime curves. -/
abbrev curveOver (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (i : CodimensionOnePoint Y) : (prime i).subscheme.Over (Spec (.of k)) :=
  ⟨(prime i).subschemeι ≫ (Y ↘ Spec (.of k))⟩

/-- The bilinear extension agrees with restriction of the divisor class, even on
a singular prime curve and for negative multiplicities. -/
theorem pairing_eq_degree (i : CodimensionOnePoint X) (D : SchemeWeilDivisor X) :
    let _ := curveOver k i
    h.pairing (Finsupp.single i 1) D =
      intersectionNumber k (prime i).subschemeι (h.line D) := by
  intro over
  have := h.proper
  have : IsProper ((prime i).subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper ((prime i).subschemeι ≫ (X ↘ Spec (.of k))))
  have : RelativeDimensionLE 1 ((prime i).subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (h.curveDim i).le
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    k (X := (prime i).subscheme) (h.curveDim i).le
  rw [line, intersectionNumber_prod_of_isIntegral, pairing, Finsupp.linearCombination_single,
    one_smul, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, intersectionNumber_zpow_of_isIntegral, zsmul_eq_mul, Int.cast_id, entry]

/-- A numerically trivial line bundle represented by a divisor pairs trivially
with every Weil divisor. -/
theorem pairing_zero (D E : SchemeWeilDivisor X) (ω : InvertibleSheaf X)
    (rep : h.line D = LineBundleClass.mk ω) (triv : TestDegrees k X ω (· = 0)) :
    h.pairing E D = 0 := by
  have hz (i : CodimensionOnePoint X) : h.pairing (Finsupp.single i 1) D = 0 := by
    let _ := curveOver k i
    rw [h.pairing_eq_degree, rep]
    exact (testDegrees_iff_intersection k _ _).mp triv _ (prime i).subschemeι rfl (h.curveDim i)
  have zero : h.pairing.flip D = 0 := by
    ext i
    exact hz i
  exact DFunLike.congr_fun zero E

end RegularSurface

namespace CartierMultiple

variable (k : Type u) [Field k] {X Y C T : Scheme.{u}} [C.Over (Spec (.of k))]

/-- Pull back the line bundle and retain the denominator. -/
@[expose] def pull (f : Y ⟶ X) (D : CartierMultiple X) : CartierMultiple Y :=
  ⟨D.q, D.pos, LineBundleClass.pullback f D.L⟩

/-- A contracted curve pairs trivially with classes pulled back from the target. -/
theorem contracted (i : C ⟶ Y) (f : Y ⟶ X) (g : C ⟶ T) (j : T ⟶ X)
    (w : i ≫ f = g ≫ j) {t : T} (ht : ∀ y : T, y ⤳ t) (D : CartierMultiple X) :
    (D.pull f).degree k i = 0 := by
  rw [degree, pull, intersectionNumber_pullback, intersectionNumber_eq_zero_of_eq_comp k _ g j w ht]
  simp

/-- Projection formula along a finite flat map on integral curves. This applies
to strict transforms mapping isomorphically to the original curve with n = 1. -/
theorem projection [T.Over (Spec (.of k))] [IsIntegral T] [IsIntegral C]
    [IsProper (T ↘ Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (dimT : topologicalKrullDim T = 1) (dimC : topologicalKrullDim C = 1)
    (i : C ⟶ Y) (f : Y ⟶ X) (g : C ⟶ T) [g.IsOver (Spec (.of k))] [IsFinite g] [Flat g]
    (j : T ⟶ X) (w : i ≫ f = g ≫ j) {n : ℕ} (rank : ∀ x, g.finrank x = n)
    (D : CartierMultiple X) : (D.pull f).degree k i = n * D.degree k j := by
  have : RelativeDimensionLE 1 (T ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr dimT.le
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    k (X := T) dimT.le
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    k (X := C) dimC.le
  rw [degree, pull, degree]
  simp only [intersectionNumber_pullback_of_finrank_eq k g j rank f w,
    Int.cast_mul, Int.cast_natCast, mul_div_assoc]

end CartierMultiple

end Surfaces.Red
