/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.CurveLines
public import Surfaces.Red.Duality.Powers
public import TauCeti.AlgebraicGeometry.Cohomology.DimensionShifting

/-! # Extending the curve trace from line bundles to coherent sheaves -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Red.CurveDuality

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {R : X.Modules} (tr : Cohomology R 1 →ₗ[k] k)

/-- Pairing with a fixed trace commutes with finite direct sums. -/
theorem perfect_sum {I : Type u} [Finite I] (f : I → X.Modules) [HasBiproduct f]
    (perf : ∀ i, Function.Bijective
      (fun b : f i ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b 1))) :
    Function.Bijective (fun b : (⨁ f) ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b 1)) :=
  TopTrace.perfect_sum tr f perf

variable {a : LineBundleClass X} (amp : a.IsAmple)
    (perf : ∀ L : InvertibleSheaf X, Function.Bijective
      (fun b : L.obj ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b 1)))

include amp perf in
/-- Twist until globally generated, then untwist the free cover. -/
theorem perfect_cover (M : X.Modules) [M.IsFinitePresentation] :
    ∃ (P : X.Modules) (_ : P.IsFinitePresentation) (q : P ⟶ M), Epi q ∧
      Function.Bijective (fun b : P ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b 1)) :=
  TopTrace.perfect_cover tr amp perf M

include amp perf in
/-- A map is detected on a cover, hence by its functional on first cohomology. -/
theorem pairing_injective (M : X.Modules) [M.IsFinitePresentation] :
    Function.Injective (fun b : M ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b 1)) :=
  TopTrace.pairing_injective tr amp perf M

variable [X.IsCurveOver k] [IsNormalScheme X]

include amp perf in
/-- A functional lifts to a representing map on the cover. Its restriction
to the kernel vanishes by injectivity there, so the map descends. -/
theorem of_lines : TraceDuality k X 1 R := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have : ∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  apply TopTrace.of_lines tr amp perf
  intro M N _ _ q _
  exact cohomologyMap_one_surjective_of_epi_of_isCurveOver k q

/-- Duality on a normal projective curve with exact constants, for every
finitely presented coefficient sheaf and with a single trace. -/
theorem exists_trace (constants : Function.Bijective (baseRingToGlobalSections k X))
    {a : LineBundleClass X} (ample : a.IsAmple) :
    ∃ W : InvertibleSheaf X, TraceDuality k X 1 W.obj := by
  obtain ⟨W, t, perfect⟩ := exists_line_trace constants
  exact ⟨W, of_lines t ample perfect⟩

end Surfaces.Red.CurveDuality
