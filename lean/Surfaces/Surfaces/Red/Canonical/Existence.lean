/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Spreading

/-! # Constructing the relative canonical Weil divisor for a finite height-one map -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Filter

namespace Surfaces.Red.Canonical

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
  [IsNoetherian Y] [IsNormalScheme X] [IsNormalScheme Y] {p : ℕ}

/-- The rank-one integral dual has a Weil divisor. At almost every prime
both the rational frame and its inverse are regular. -/
theorem exists_duality (f : Y ⟶ X) [IsDominant f] [IsFinite f]
    [ExpChar X.functionField p] (hp : 1 < p)
    (height : ∀ t, Frobenius.HeightOne p (f.stalkMap t).hom) :
    let _ := f.functionFieldMap.hom.toAlgebra
    ∃ D : SchemeWeilDivisor Y, FiniteDuality X.functionField D := by
  classical
  intro alg
  obtain ⟨fin, ht⟩ := height_at f (by omega) (genericPoint Y) height
  have := inseparable ht
  have := expChar_of_injective_algebraMap (algebraMap X.functionField Y.functionField).injective p
  obtain ⟨n, dim⟩ := IsPurelyInseparable.finrank_eq_pow X.functionField Y.functionField p
  obtain ⟨τ, action⟩ := dual_frame X.functionField Y.functionField
  have frame (t : CodimensionOnePoint Y) :
      ∃ g : Y.functionField, g ≠ 0 ∧
        ∀ φ, IntegralDual (localRing t) φ ↔ g * τ φ ∈ localRing t := by
    obtain ⟨x, loc, gen⟩ := local_bases f hp height dim t
    obtain ⟨b, hb⟩ := rational_basis hp ht gen (top_ne hp ht dim gen)
    let _ : NeZero p := ⟨by omega⟩
    refine local_frame t τ action b ?_ (integral_coordinates hp ht loc b hb)
    intro i
    rw [hb, mon]
    exact (localRing t).prod_mem fun j _ ↦ (localRing t).pow_mem
      (loc ▸ Subring.subset_closure (Or.inr (Set.mem_range_self j))) _
  choose g nz test using frame
  let b := Module.finBasis X.functionField Y.functionField
  have reg : ∀ᶠ t : CodimensionOnePoint Y in cofinite, ∀ i, b i ∈ localRing t :=
    eventually_all.mpr fun i ↦ almost_regular _
  have bound : ∀ᶠ t : CodimensionOnePoint Y in cofinite, ∀ i, τ (b.coord i) ∈ localRing t :=
    eventually_all.mpr fun i ↦ almost_regular _
  let d (t : CodimensionOnePoint Y) := Y.ord (g t) (t : Y)
  have support : (Function.support d).Finite := by
    change {t | ¬ d t = 0}.Finite
    rw [← eventually_cofinite]
    filter_upwards [reg, bound, almost_integral f (by omega) ht (τ.symm 1)] with t r c a
    have pos := (test t _).mp a
    rw [LinearEquiv.apply_symm_apply, mul_one] at pos
    have inv := (test t (τ.symm (g t)⁻¹)).mpr (by
      rw [LinearEquiv.apply_symm_apply, mul_inv_cancel₀ (nz t)]
      exact one_mem _)
    have m := dual_bound b r τ (g := 1) (fun i ↦ by rw [one_mul]; exact c i) inv
    rw [one_mul, LinearEquiv.apply_symm_apply] at m
    have low := regular_order t m
    rw [Scheme.ord_inv] at low
    exact le_antisymm (neg_nonneg.mp low) (regular_order t pos)
  exact ⟨Finsupp.ofSupportFinite d support, τ, action, fun t ↦ ⟨g t, nz t, rfl, test t⟩⟩

section Surface

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [ExpChar k p]

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [IsNormalScheme X] in
/-- On the normalized reduction, construct the relative divisor and the two
parts of the correction simultaneously. No duality datum is required as input. -/
theorem finite_formula (h : RegularSurface k X)
    (N : NormalizedChange k (frobeniusBase k p) (X ↘ Spec (.of k)))
    (hp : 1 < p) [IsFinite (frobeniusBase k p)] (ω : InvertibleSheaf X)
    (bad : ¬ IsReduced (pullback (X ↘ Spec (.of k)) (frobeniusBase k p))) :
    let _ := h.integral
    let _ := N.integral
    let _ := N.proper
    let _ := isNoetherian_of_finiteType
      (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (frobeniusBase k p))
    let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (frobeniusBase k p)
    let _ : IsDominant f := (Frobenius.normalized_height h N (by omega)).1
    let _ := f.functionFieldMap.hom.toAlgebra
    let L := LineBundleClass.pullback f (LineBundleClass.mk ω)
    let m := Frobenius.multiple h N
    ∃ (D : SchemeWeilDivisor N.Y) (P Q : Scheme.CartierDivisor N.Y)
      (M F : SchemeWeilDivisor N.Y), FiniteDuality X.functionField D ∧
      P.toLineBundleClass = L ∧ Movable M ∧ M ≠ 0 ∧ Fixed (M + F) F ∧
      Q.toWeilDivisor = D + P.toWeilDivisor + (p - 1) • (M + F) ∧
      Q.toLineBundleClass = L ∧
      m (D + P.toWeilDivisor) * (m M * m F) ^ (p - 1) = L ^ p := by
  intro ix iy pr no f dom alg L m
  have := N.finite
  have := N.normal
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  obtain ⟨D, hd⟩ := exists_duality f hp (Frobenius.normalized_height h N (by omega)).2
  obtain ⟨P, Q, M, F, data⟩ := pullbackFormula h N hp ω D bad hd
  exact ⟨D, P, Q, M, F, hd, data⟩

end Surface

end Surfaces.Red.Canonical
