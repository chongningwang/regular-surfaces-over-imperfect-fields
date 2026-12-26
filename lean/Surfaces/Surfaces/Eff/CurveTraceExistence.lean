/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DualizingAt
public import Surfaces.Red.Constants
public import Surfaces.Red.Duality.TopTrace
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.SerreDuality

/-! # Curve duality over the exact field of constants

Adapted from Red's Duality/CurveLines and Duality/CurvePresentation.
We construct the trace in Eff's `DualizingAt` formulation. Both ruling bases
and binary covers supply an ample class and exact constants.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

open Surfaces.Red

namespace Surfaces.Eff.CurveTrace

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]

/-- A nonzero map of line bundles is surjective on first cohomology.
After cancelling the target it is the inclusion of an effective Cartier ideal. -/
theorem surjective_one (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsCurveOver k] (L W : InvertibleSheaf X) (f : L.obj ⟶ W.obj) (ne : f ≠ 0) :
    Function.Surjective (cohomologyMapBaseLinear k X f 1) := by
  refine TopTrace.surjective k L W (fun I eff _ ↦ ?_) f ne
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have := eff.isFinite_subschemeι_comp (f := X ↘ Spec (.of k))
  have h := I.subsingleton_cohomology_one_tensor_pushforwardSubscheme k
    ((InvertibleSheaf.toFixedRankOne X).obj W)
  rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj] at h
  exact h

open Trace

/-- A nonzero functional gives an injection by surjectivity on H¹.
The dimension identity for complementary line bundles makes it a bijection. -/
theorem perfect_line (L M W : InvertibleSheaf X) (tr : Cohomology W.obj 1 →ₗ[k] k)
    (ne : tr ≠ 0) (eq : mk L * mk M = mk W)
    [FiniteDimensional k (Cohomology L.obj 1)] [FiniteDimensional k (Cohomology M.obj 0)]
    (dim : Module.finrank k (Cohomology L.obj 1) = Module.finrank k (Cohomology M.obj 0)) :
    Function.Bijective (fun f : L.obj ⟶ W.obj ↦ tr.comp (cohomologyMapBaseLinear k X f 1)) := by
  exact TopTrace.perfect_line L M W tr ne eq (surjective_one k L W) dim

/-- Choose one nonzero trace on the canonical bundle, valid simultaneously
for every line bundle on the normal curve with exact constants. -/
theorem exists_line_trace [IsNormalScheme X]
    (constants : Function.Bijective (baseRingToGlobalSections k X)) :
    ∃ (W : InvertibleSheaf X) (tr : Cohomology W.obj 1 →ₗ[k] k), ∀ L : InvertibleSheaf X,
      Function.Bijective (fun f : L.obj ⟶ W.obj ↦ tr.comp (cohomologyMapBaseLinear k X f 1)) := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have : ∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have closed := exact_constants constants
  have ex := Scheme.IsCurveOver.valuativeCriterion_existence k X
  have low := Scheme.IsCurveOver.coheight_le_one (X := X) (k := k)
  have hF := Scheme.IsCurveOver.isFunctionField (X := X) (k := k)
  let W := InvertibleSheaf.canonicalBundle ex low hF closed
  have one := InvertibleSheaf.finrank_cohomology_one_eq_one_of_mk_eq_canonicalBundle
    ex low hF closed W rfl
  have := finiteDimensional_cohomology_of_isCurveOver k W.obj 1
  have : Nontrivial (Module.Dual k (Cohomology W.obj 1)) :=
    Module.finrank_pos_iff.mp (by rw [Subspace.dual_finrank_eq, one]; decide)
  obtain ⟨tr, ne⟩ := exists_ne (0 : Module.Dual k (Cohomology W.obj 1))
  refine ⟨W, tr, fun L ↦ ?_⟩
  have := finiteDimensional_cohomology_of_isCurveOver k L.obj 1
  have := finiteDimensional_cohomology_of_isCurveOver k (W.tensorProduct L.dual).obj 0
  apply perfect_line L (W.tensorProduct L.dual) W tr ne
  · rw [mk_tensorProduct, ← inv_mk, mul_comm (mk W), mul_inv_cancel_left]
  · exact InvertibleSheaf.finrank_cohomology_one_eq_finrank_cohomology_zero_tensor_dual
      ex low hF closed L W rfl

/-- Extend the common trace to finitely presented modules by ample presentations. -/
theorem exists_trace [IsNormalScheme X]
    (constants : Function.Bijective (baseRingToGlobalSections k X))
    (ample : ∃ a : LineBundleClass X, a.IsAmple) :
    ∃ W : InvertibleSheaf X, DualizingAt k X 1 W.obj := by
  obtain ⟨W, t, perfect⟩ := exists_line_trace constants
  obtain ⟨a, amp⟩ := ample
  have := Scheme.IsCurveOver.isNoetherian k X
  have : ∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  refine ⟨W, ?_⟩
  apply TopTrace.of_lines t amp perfect
  intro M N _ _ q _
  exact cohomologyMap_one_surjective_of_epi_of_isCurveOver k q

end Surfaces.Eff.CurveTrace
