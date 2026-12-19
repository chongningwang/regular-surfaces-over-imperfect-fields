/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Comparison
public import Surfaces.Red.Duality.Trace
public import Surfaces.Red.Mori
public import TauCeti.AlgebraicGeometry.CartierDivisor.Degree
public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
import all Surfaces.Red.Mori

/-! # The canonical degree formula on a finite height-one change of a curve -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass
open scoped TensorProduct

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {C Y : Scheme.{u}} [C.Over (Spec (.of k))]

/-- The canonical degree over k, allowing the curve to have more constants. -/
@[expose] noncomputable def curveCanonicalDegree (k : Type u) [Field k] (C : Scheme.{u})
    [C.Over (Spec (.of k))] : ℤ :=
  2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) -
  2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial C).obj 0) : ℤ)

/-- The trace gives both ranks in the Euler characteristic of the dualizing bundle. -/
theorem TraceDuality.curve_degree [C.IsCurveOver k] [IsNormalScheme C]
    {ω : InvertibleSheaf C} (can : TraceDuality k C 1 ω.obj) :
    ω.eulerDegree k = curveCanonicalDegree k C := by
  have := Scheme.IsCurveOver.isNoetherian k C
  have (t : CodimensionOnePoint C) : IsDiscreteValuationRing (C.presheaf.stalk (t : C)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k (X := C)
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have := InvertibleSheaf.finiteDimensional_cohomology_one k
    (Scheme.IsCurveOver.coheight_le_one (k := k)) ω
  have zero := Trace.ranks_of_trace (InvertibleSheaf.trivial C) ω can (by rw [mk_trivial, one_mul])
  have one := Trace.ranks_of_trace ω (InvertibleSheaf.trivial C) can (by rw [mk_trivial, mul_one])
  rw [InvertibleSheaf.eulerDegree_eq_finrank_sub, curveCanonicalDegree, one, ← zero]
  ring

namespace Canonical

variable [C.IsCurveOver k] [IsNormalScheme C] {p : ℕ}

open SchemeWeilDivisor in
/-- The nonzero correction has degree at least the degree of the constant
field. This bound is over k even when the normalization has new constants. -/
theorem correction_degree [IsNoetherian C] {T : SchemeWeilDivisor C}
    (pos : 0 < T) :
    0 < relativeDegree (C ↘ Spec (.of k)) T ∧
    (Module.finrank k (Cohomology (InvertibleSheaf.trivial C).obj 0) : ℤ) ≤
      relativeDegree (C ↘ Spec (.of k)) T := by
  have low := Scheme.IsCurveOver.coheight_le_one (X := C) (k := k)
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k (X := C)
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have (t : CodimensionOnePoint C) : IsDiscreteValuationRing (C.presheaf.stalk (t : C)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  let q := C ↘ Spec (.of k)
  have ht : 0 < relativeDegree q T := by
    let w := fun t : CodimensionOnePoint C ↦ (q.residueDegree t : ℤ)
    have hw (t : CodimensionOnePoint C) : 0 < w t := by
      have cl := TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
        low t.property
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (q.residueDegree_ne_zero_of_isClosed cl))
    rw [relativeDegree_apply, ← WeilDivisor.weightedDegree_apply w]
    exact WeilDivisor.weightedDegree_pos_of_pos (fun t _ ↦ hw t) pos.le pos.ne'
  have dvd := LineBundleClass.finrank_cohomology_zero_trivial_dvd_eulerDegree k
    (isField_of_universallyClosed k q) (SchemeWeilDivisor.toLineBundleClass low T)
  rw [eulerDegree_toLineBundleClass] at dvd
  exact ⟨ht, Int.le_of_dvd ht dvd⟩

open SchemeWeilDivisor in
/-- Take degrees in the correction formula over the original field. The scale
is the rank of the finite map. The correction counts residue degrees over k. -/
theorem curve_change [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsNormalScheme Y]
    [IsNoetherian C] [IsNoetherian Y] (f : Y ⟶ C) [f.IsOver (Spec (.of k))]
    [IsFinite f] [IsDominant f] (hp : 1 < p)
    (height : ∀ t, Frobenius.HeightOne p (f.stalkMap t).hom)
    {ω : InvertibleSheaf C} (can : TraceDuality k C 1 ω.obj)
    (P : Scheme.CartierDivisor Y)
    (rep : P.toLineBundleClass = LineBundleClass.pullback f (mk ω))
    (corr : let _ := f.functionFieldMap.hom.toAlgebra
            ∃ D : SchemeWeilDivisor Y, FiniteDuality C.functionField D ∧
              Conclusion p P.toWeilDivisor (D + P.toWeilDivisor) True) :
    ∃ T : SchemeWeilDivisor Y, 0 < T ∧
      let r : ℤ := Module.finrank f.functionFieldMap.hom.fieldRange Y.functionField
      let t := relativeDegree (Y ↘ Spec (.of k)) T
      0 < r ∧ 0 < t ∧
        (Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 0) : ℤ) ≤ t ∧
        r * curveCanonicalDegree k C = curveCanonicalDegree k Y + (p - 1 : ℤ) * t := by
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨D, dual, M, F, mov, fixed, eq, ne⟩ := corr
  have dc := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k
  have dy := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := Y) k
  have low := Scheme.IsCurveOver.coheight_le_one (X := Y) (k := k)
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr dc.le
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k (X := C) dc.le
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k (X := Y) dy.le
  have (t : CodimensionOnePoint C) : IsDiscreteValuationRing (C.presheaf.stalk (t : C)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have (t : CodimensionOnePoint Y) : IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have := Scheme.IsCurveOver.valuationRing_stalk k C
  have := f.flat_of_isDominant_of_valuationRing
  let A := D + P.toWeilDivisor
  have tr : TraceDuality k Y 1 (toInvertibleSheaf low A).obj := by
    rw [toInvertibleSheaf_obj]
    exact trace_divisor f (by omega : 0 < p) height can D P rep dual
  have deg := tr.curve_degree
  rw [InvertibleSheaf.eulerDegree_eq_relativeDegree k low
    (eqToIso (toInvertibleSheaf_obj low A))] at deg
  have pull := eulerDegree_pullback_of_isDominant k f (mk ω)
  rw [← rep, Scheme.CartierDivisor.eulerDegree_toLineBundleClass low,
    Scheme.CartierDivisor.relativeDegree_apply, eulerDegree_mk, can.curve_degree] at pull
  have rank := f.one_le_finrank_map (genericPoint Y)
  rw [f.finrank_eq_finrank_fieldRange_functionFieldMap] at rank
  have eff := add_pos_of_pos_of_nonneg (lt_of_le_of_ne mov.1 (ne trivial).symm) fixed.1
  obtain ⟨pos, bound⟩ := correction_degree (k := k) eff
  refine ⟨M + F, eff, Nat.cast_pos.mpr rank, pos, bound, ?_⟩
  rw [← pull, ← relativeDegree_eq_of_linearlyEquivalent k low eq, map_add, map_nsmul,
    nsmul_eq_mul, Nat.cast_sub hp.le, Nat.cast_one, ← deg]

end Canonical

variable {p : ℕ} [ExpChar k p] [C.IsCurveOver k] [IsNormalScheme C]

/-- Derive the curve input from Serre duality on the original curve. No
canonical bundle, degree comparison or constant field is supplied upstairs. -/
theorem CurveFormula.of_trace (hp : 3 ≤ p)
    (constants : Function.Bijective (baseRingToGlobalSections k C))
    {ω : InvertibleSheaf C} (can : TraceDuality k C 1 ω.obj) :
    CurveFormula p (C ↘ Spec (.of k)) (curveCanonicalDegree k C) := by
  intro bad
  obtain ⟨K, field, alg, fin, base, nr⟩ := Canonical.finite_obstruction (by omega : 1 < p) bad
  have := exact_constants constants
  have : GeometricallyIrreducible (C.fromSpecStalk (genericPoint C) ≫ (C ↘ Spec (.of k))) := by
    rw [Scheme.fromSpecStalk_genericPoint_comp_over]
    exact field_irreducible (exact_constants constants)
  have := GeometricallyIrreducible.of_comp_isDominant (C.fromSpecStalk (genericPoint C))
    (C ↘ Spec (.of k))
  let N := NormalizedChange.ofProper (X := C) K (Spec.algebraMap k K)
  let f := N.π ≫ pullback.fst (C ↘ Spec (.of k)) (Spec.algebraMap k K)
  have := N.integral
  have := N.normal
  have := N.finite
  have := N.proper
  have := Scheme.IsCurveOver.isNoetherian k C
  have := isNoetherian_of_finiteType
    (N.π ≫ pullback.snd (C ↘ Spec (.of k)) (Spec.algebraMap k K))
  have : IsFinite (Spec.algebraMap k K) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let _ : N.Y.Over (Spec (.of k)) := ⟨f ≫ (C ↘ Spec (.of k))⟩
  have : f.IsOver (Spec (.of k)) := ⟨rfl⟩
  obtain ⟨dom, height⟩ := Frobenius.normal_extension_height base N
  have homeo := Canonical.height_homeomorph f (by omega : 0 < p) height
  have : N.Y.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨N.integral,
    inferInstanceAs (IsProper (f ≫ (C ↘ Spec (.of k)))),
    homeo.topologicalKrullDim_eq.trans (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)⟩
  obtain ⟨P, rep⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective
    (LineBundleClass.pullback f (mk ω))
  obtain ⟨T, _, hr, ht, bound, eq⟩ := Canonical.curve_change f (by omega : 1 < p) height can P
    rep (Canonical.normalized_correction (by omega : 1 < p) base N nr P.toWeilDivisor)
  -- Reserve one unit of correction and absorb the rest into the lower bound.
  let t := SchemeWeilDivisor.relativeDegree (N.Y ↘ Spec (.of k)) T
  refine ⟨_, curveCanonicalDegree k N.Y + (p - 1 : ℤ) * (t - 1), 1, hr, ?_, by decide, ?_⟩
  · have := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ p - 1 by omega)
      (show 0 ≤ t - 1 by omega)
    unfold curveCanonicalDegree
    omega
  rw [eq]
  ring

end Surfaces.Red
