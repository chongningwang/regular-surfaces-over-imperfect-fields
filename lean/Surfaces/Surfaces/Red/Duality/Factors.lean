/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Twisting

/-! # First cohomology and sections on a regular surface -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.Serre

universe u

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {a : LineBundleClass X}

open RegularSurface
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open AlgebraicGeometry.Scheme.IdealSheafData

include h

/-- High twists make the quotient supported on a prime curve acyclic in degree one. -/
theorem good_prime (pos : ∀ t, let _ := curveOver k t
    0 < intersectionNumber k (prime t).subschemeι a) (t : CodimensionOnePoint X) :
    Good a (prime t).sheafι := by
  let _ := curveOver k t
  have := h.prime_curve t
  have : RelativeDimensionLE 1 ((prime t).subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (h.curveDim t).le
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    (X := (prime t).subscheme) (h.curveDim t).le
  obtain ⟨c, bound⟩ := CurveBounds.bound h t
  intro b
  let I := prime t
  filter_upwards [eventually_ge_atTop (c - intersectionNumber k I.subschemeι b + 1).toNat]
    with n hn F rep
  let P := (InvertibleSheaf.pullback I.subschemeι).obj F
  have high : c < P.eulerDegree k := by
    have eq : intersectionNumber k I.subschemeι (b * a ^ n) = P.eulerDegree k := by
      rw [← rep, intersectionNumber_def, pullback_mk, eulerDegree_mk]
    rw [← eq, intersectionNumber_mul_of_isIntegral, intersectionNumber_pow_of_isIntegral]
    have lo := le_mul_of_one_le_right (Int.natCast_nonneg n)
      (show 1 ≤ intersectionNumber k I.subschemeι a from pos t)
    omega
  have := bound P high
  let E := (InvertibleSheaf.toFixedRankOne X).obj F
  have hE : E.obj.obj = F.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  have rest : Subsingleton (Cohomology (F.obj ⊗ I.pushforwardSubscheme) 1) := by
    rw [← hE]
    have : Subsingleton (Cohomology ((pushforward I.subschemeι).obj
        ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E.obj).obj) 1) := by
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj, hE, ← InvertibleSheaf.pullback_obj_obj]
      exact (I.subschemeι.cohomologyPushforwardBaseLinearEquiv k P.obj 1).injective.subsingleton
    exact (cohomologyBaseLinearEquivOfIso k (I.tensorPushforwardSubschemeIso E.obj) 1).injective
      |>.subsingleton
  intro y
  obtain ⟨z, hz⟩ := (exact_cohomologyMap_cohomologyMap
    (I.shortExact_tensor_toPushforwardSubscheme F.obj) 1 y).mp (@Subsingleton.elim _ rest _ _)
  refine ⟨z, ?_⟩
  rw [cohomologyMapLinear_apply, cohomologyFunctor_map]
  exact hz

/-- Factor an effective Cartier divisor into prime curves and compose the
surjections. No irreducibility hypothesis on a hyperplane section is needed. -/
theorem good_ideal (pos : ∀ t, let _ := curveOver k t
    0 < intersectionNumber k (prime t).subschemeι a)
    {I : X.IdealSheafData} (eff : I.IsEffectiveCartier) : Good a I.sheafι := by
  classical
  have := h.integral
  have := h.proper
  have := h.regularScheme
  have := h.factorial
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let P (D : SchemeWeilDivisor X) := ∃ (J : X.IdealSheafData) (c : J.IsEffectiveCartier),
    c.toCartierDivisor.toWeilDivisor = D ∧ Good a J.sheafι
  have zero : P 0 := by
    refine ⟨⊤, isEffectiveCartier_top X, ?_, good_iso _ _⟩
    rw [IsEffectiveCartier.toCartierDivisor_top, toWeilDivisor_eq_zero_iff]
  have add {D E} (p : P D) (q : P E) : P (D + E) := by
    obtain ⟨J, c, rfl, hj⟩ := p
    obtain ⟨K, d, rfl, hk⟩ := q
    refine ⟨J * K, TauCeti.isEffectiveCartier_mul c d, ?_, good_mul c hj hk⟩
    rw [IsEffectiveCartier.toCartierDivisor_mul c d, ← toWeilDivisorHom_apply, map_add,
      toWeilDivisorHom_apply, toWeilDivisorHom_apply]
  have one (t : CodimensionOnePoint X) : P (Finsupp.single t 1) :=
    ⟨prime t, h.cartier t, by
      rw [WeilDivisor.single_eq_zsmul_ofPoint, one_smul]
      exact toWeilDivisor_toCartierDivisor_vanishingIdeal_closure_singleton t,
      good_prime h pos t⟩
  have single (t : CodimensionOnePoint X) (n : ℕ) : P (Finsupp.single t (n : ℤ)) := by
    induction n with
    | zero => simpa using zero
    | succ n ih =>
      rw [Nat.cast_succ, Finsupp.single_add]
      exact add ih (one t)
  let D := eff.toCartierDivisor.toWeilDivisor
  have nn : 0 ≤ D := (isEffective_iff_toWeilDivisor_nonneg _).mp eff.isEffective_toCartierDivisor
  have sum (S : Finset (CodimensionOnePoint X)) : P (∑ t ∈ S, Finsupp.single t (D t)) := by
    induction S using Finset.induction_on with
    | empty => simpa using zero
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      have p := single i (D i).toNat
      rw [Int.toNat_of_nonneg (show 0 ≤ D i from nn i)] at p
      exact add p ih
  have result : P (D.sum Finsupp.single) := sum D.support
  rw [Finsupp.sum_single] at result
  obtain ⟨J, c, eq, good⟩ := result
  rwa [← (c.toCartierDivisor_eq_iff eff).mp (toWeilDivisor_injective eq)]

/-- A nonzero section gives a fixed effective Cartier ideal after tensoring
with the dual. Thus multiplication is eventually surjective on H¹. -/
theorem good_section (pos : ∀ t, let _ := curveOver k t
    0 < intersectionNumber k (prime t).subschemeι a)
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (ne : s ≠ 0) :
    Good a (L.obj.unitHomEquiv.symm (L.obj.sectionsEquivTop.symm s)) := by
  have := h.integral
  let M := L.dual
  let e : M.obj ⊗ L.obj ≅ 𝟙_ X.Modules := (β_ M.obj L.obj) ≪≫ L.evaluationDualIso
  let φ := Trace.multiply M L s ≫ e.hom
  have nz : φ ≠ 0 := by
    intro z
    have eq := (Limits.comp_eq_zero_iff_of_mono e.hom).mp z
    have zero := Trace.multiply_add M L 0 0
    rw [zero_add, eq_comm, add_eq_left] at zero
    exact ne ((Trace.multiply_bijective M L).1 (eq.trans zero.symm))
  have := M.mono_of_ne_zero_to_unit φ nz
  have hi := good_ideal h pos (M.isEffectiveCartier_imageIdealSheaf φ)
  have good : Good a φ := by
    rw [← φ.imageIdealSheafIso_hom_ι]
    exact (good_iso _ _).comp hi
  have step := good.comp (good_iso a e.inv)
  unfold φ Trace.multiply at step
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at step
  exact (good_tensor M).mp step.right

end Surfaces.Red.Serre
