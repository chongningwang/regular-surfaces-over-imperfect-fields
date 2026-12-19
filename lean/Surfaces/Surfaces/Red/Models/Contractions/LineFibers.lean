/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Numerical
public import Surfaces.Red.Intersection.PrimeSupport
public import Surfaces.Red.Intersection.Vertical
public import TauCeti.AlgebraicGeometry.CartierDivisor.Degree
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.FieldTower
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! # Closed projective lines as prime divisors of a ruling -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass Scheme.IdealSheafData Scheme.Modules

namespace Surfaces.Red

open RegularSurface

universe u

/-- Each scheme-theoretic closed fiber is a projective line over its residue field. -/
@[expose] def ProjectiveLineFibers {X B : Scheme.{u}} (g : X ⟶ B) : Prop :=
  ∀ b : B, IsClosed {b} →
    ∃ i : projectiveLine (B.residueField b) ⟶ X,
      IsPullback i (projectiveLine (B.residueField b) ↘ Spec (.of ↥(B.residueField b)))
        g (B.fromSpecResidueField b)

namespace ProjectiveLineFibers

private theorem closed_codim (k : Type u) [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))]
    [B.IsCurveOver k] {b : B} (cl : IsClosed {b}) : Order.coheight b = 1 := by
  have eq := coheight_add_height_eq_topologicalKrullDim k b
  rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one k, Scheme.height_of_isClosed cl,
    WithBot.coe_zero, add_zero] at eq
  exact WithBot.coe_eq_coe.mp eq

private theorem closed_cartier (k : Type u) [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))]
    [B.IsCurveOver k] [IsNormalScheme B] (j : CodimensionOnePoint B) :
    ∃ c : (prime j).IsEffectiveCartier,
      eulerDegree k (mk c.toInvertibleSheaf)⁻¹ = (B ↘ Spec (.of k)).residueDegree j := by
  have := Scheme.IsCurveOver.isNoetherian k B
  have := TauCeti.AlgebraicGeometry.IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := B) k).le
  have dim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := B)
  have (x : B) : UniqueFactorizationMonoid (B.presheaf.stalk x) :=
    IsRegular.uniqueFactorizationMonoid_stalk x ((dim x).trans (by norm_num))
  have (t : CodimensionOnePoint B) : IsDiscreteValuationRing (B.presheaf.stalk (t : B)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have c : (prime j).IsEffectiveCartier :=
    isEffectiveCartier_vanishingIdeal_closure_singleton j.property
  refine ⟨c, ?_⟩
  rw [← c.toLineBundleClass_toCartierDivisor,
    TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.eulerDegree_toLineBundleClass dim,
    TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.relativeDegree_apply,
    toWeilDivisor_toCartierDivisor_vanishingIdeal_closure_singleton,
    SchemeWeilDivisor.relativeDegree_ofPoint]

variable {k : Type u} [Field k] {X B : Scheme.{u}} [X.Over (Spec (.of k))]
    [B.Over (Spec (.of k))] [B.IsCurveOver k] {g : X ⟶ B}
    (fib : ProjectiveLineFibers g) (h : RegularSurface k X)
    (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))

include fib h base in
omit [B.IsCurveOver k] in
/-- Identify the ideal of a closed fiber and compute its two cohomology ranks over k. -/
theorem prime_fiber {b : B} (cl : IsClosed {b}) :
    ∃ t : CodimensionOnePoint X, prime t = (B.fromSpecResidueField b).ker.comap g ∧
      weight k t = (B ↘ Spec (.of k)).residueDegree b ∧ curveGenus k t = 0 := by
  obtain ⟨i, sq⟩ := fib b cl
  have := isClosed_singleton_iff_isClosedImmersion.mp cl
  have : IsClosedImmersion i := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip
    inferInstance
  let F := ↥(B.residueField b)
  obtain ⟨t, e, iso, fac⟩ := h.curve_prime i (Scheme.IsCurveOver.topologicalKrullDim_eq_one F)
  refine ⟨t, ?_, ?_⟩
  · rw [← ker_eq_comap_of_isPullback _ sq, ← fac, Scheme.Hom.ker_comp_of_isIso, ker_subschemeι]
  let _ := curveOver k t
  let _ : (projectiveLine F).Over (Spec (.of k)) :=
    ⟨e ≫ (prime t).subscheme ↘ Spec (.of k)⟩
  have : e.IsOver (Spec (.of k)) := ⟨rfl⟩
  have comp : (projectiveLine F ↘ Spec (.of F)) ≫ Spec.algebraMap k F =
      projectiveLine F ↘ Spec (.of k) := by
    refine (congrArg ((projectiveLine F ↘ Spec (.of F)) ≫ ·)
      (B.fromSpecResidueField_comp_over k b).symm).trans ?_
    rw [← Category.assoc, ← sq.w, ← fac,
      Category.assoc, base]
    rfl
  constructor
  · dsimp only [weight]
    rw [← Scheme.Hom.finrank_cohomology_trivial_of_isIso e k 0,
      finrank_cohomology_eq_finrank_mul comp, projectiveLine.finrank_cohomology_zero_trivial,
      mul_one, Scheme.Hom.residueDegree_eq_finrank, ← Scheme.residueFieldBaseAlgebra_eq_compHom k]
  · dsimp only [curveGenus]
    rw [← Scheme.Hom.finrank_cohomology_trivial_of_isIso e k 1]
    exact Module.finrank_zero_of_subsingleton

include fib h base in
/-- A closed fiber is a single reduced prime, and its line bundle is the
pullback of the point class, of degree equal to the weight of the fiber. -/
theorem fiber_class [IsNormalScheme B] {b : B} (cl : IsClosed {b}) :
    ∃ (t : CodimensionOnePoint X) (L : LineBundleClass B),
      ((prime t).support : Set X) = g ⁻¹' {b} ∧
      h.line (Finsupp.single t 1) = LineBundleClass.pullback g L ∧
      eulerDegree k L = weight k t ∧ curveGenus k t = 0 := by
  obtain ⟨t, eq, wt, gen⟩ := fib.prime_fiber h base cl
  let j : CodimensionOnePoint B := ⟨b, closed_codim k cl⟩
  obtain ⟨c, deg⟩ := closed_cartier k j
  have ker : (B.fromSpecResidueField b).ker = prime j := by
    apply le_antisymm
    · rw [prime, ← le_support_iff_le_vanishingIdeal]
      change closure {b} ⊆ ((B.fromSpecResidueField b).ker.support : Set B)
      rw [Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField]
    · apply vanishingIdeal_le_ker_of_range_subset
      rw [Scheme.range_fromSpecResidueField]
      exact subset_closure
  rw [ker] at eq
  refine ⟨t, (LineBundleClass.mk c.toInvertibleSheaf)⁻¹, ?_, ?_, deg.trans wt.symm, gen⟩
  · have supp : ((prime j).support : Set B) = {b} := by
      rw [prime, coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk]
      exact cl.closure_eq
    rw [eq, support_comap]
    exact congrArg (g ⁻¹' ·) supp
  · rw [h.line_prime, pullback_inv]
    suffices aux : ∀ (I : X.IdealSheafData) (_ : I = (prime j).comap g)
        (d : I.IsEffectiveCartier), LineBundleClass.mk d.toInvertibleSheaf =
          LineBundleClass.pullback g (LineBundleClass.mk c.toInvertibleSheaf) from
      congrArg Inv.inv (aux _ eq _)
    rintro _ rfl d
    exact (c.pullback_mk_toInvertibleSheaf d).symm

end ProjectiveLineFibers

end Surfaces.Red
