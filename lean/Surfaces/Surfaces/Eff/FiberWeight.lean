/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.HorizontalAlbanese
public import TauCeti.AlgebraicGeometry.CartierDivisor.Degree

/-! # Cohomology of the components of a closed fiber
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.IdealSheafData Scheme.Modules

variable {k : Type u} [Field k] {X B T : Scheme.{u}}

/-- Factor a morphism with one-point image through the residue field. -/
theorem through_residue [IsReduced T] (q : T ⟶ B) {b : B} (cl : IsClosed {b})
    (sub : Set.range q ⊆ {b}) : ∃ a : T ⟶ Spec (B.residueField b),
      a ≫ B.fromSpecResidueField b = q := by
  have := isClosed_singleton_iff_isClosedImmersion.mp cl
  have ker : (B.fromSpecResidueField b).ker ≤ q.ker := by
    apply le_trans _ (vanishingIdeal_le_ker_of_range_subset q
      (Z := ⟨{b}, cl⟩) sub)
    rw [← le_support_iff_le_vanishingIdeal]
    change ({b} : Set B) ⊆ ((B.fromSpecResidueField b).ker.support : Set B)
    rw [Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField]
    exact subset_closure
  exact ⟨_, IsClosedImmersion.lift_fac _ _ ker⟩

variable [X.Over (Spec (.of k))] [B.Over (Spec (.of k))]
  {g : X ⟶ B} (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k)) {b : B}

include base in
/-- The degree of a closed point divides both cohomology dimensions
of every component of its fiber. -/
theorem fiber_divisibility (cl : IsClosed {b}) {i : CodimensionOnePoint X}
    (atb : g i = b) : ((B ↘ Spec (.of k)).residueDegree b : ℤ) ∣ weight k i ∧
      ((B ↘ Spec (.of k)).residueDegree b : ℤ) ∣ (curveGenus k i : ℤ) := by
  let _ := curveOver k i
  let T := (prime i).subscheme
  have sub : Set.range (onPrime g i) ⊆ {b} := by
    rintro _ ⟨x, rfl⟩
    exact ((specializes_prime i x).map g.continuous).mem_closed cl atb
  obtain ⟨a, ha⟩ := through_residue (onPrime g i) cl sub
  let _ : T.Over (Spec (B.residueField b)) := ⟨a⟩
  let F := ↥(B.residueField b)
  have comp : (T ↘ Spec (.of F)) ≫ Spec.algebraMap k F = T ↘ Spec (.of k) := by
    refine (congrArg (a ≫ ·) (B.fromSpecResidueField_comp_over k b).symm).trans ?_
    rw [← Category.assoc, ha, onPrime, Category.assoc, base]
    rfl
  have div (n) : Module.finrank k F ∣
      Module.finrank k (Cohomology (InvertibleSheaf.trivial T).obj n) :=
    ⟨_, finrank_cohomology_eq_finrank_mul comp _ n⟩
  rw [Scheme.Hom.residueDegree_eq_finrank, ← Scheme.residueFieldBaseAlgebra_eq_compHom k]
  exact ⟨Int.natCast_dvd_natCast.mpr (div 0), Int.natCast_dvd_natCast.mpr (div 1)⟩

theorem closed_codim (k : Type u) [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))]
    [B.IsCurveOver k] {b : B} (cl : IsClosed {b}) : Order.coheight b = 1 := by
  have eq := coheight_add_height_eq_topologicalKrullDim k b
  rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one k, Scheme.height_of_isClosed cl,
    WithBot.coe_zero, add_zero] at eq
  exact WithBot.coe_eq_coe.mp eq


theorem closed_cartier (k : Type u) [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))]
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

end Surfaces.Eff
