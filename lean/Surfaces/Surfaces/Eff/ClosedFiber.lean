/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberConnected
public import Surfaces.Eff.FiberWeight

/-! # The full divisor of a connected closed fiber
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

variable {k : Type u} [Field k] {X B : Scheme.{u}} [X.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] [B.IsCurveOver k] (h : RegularSurface k X)
  {g : X ⟶ B} (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))
  {i : CodimensionOnePoint X} {F K D : SchemeWeilDivisor X}

theorem prime_dominant_iff {X B : Scheme.{u}} [IrreducibleSpace B] (g : X ⟶ B)
    (i : CodimensionOnePoint X) :
    IsDominant (onPrime g i) ↔ g i = genericPoint B := by
  simp only [isDominant_iff_genericPoint_eq, onPrime, Scheme.Hom.comp_apply, prime,
    subschemeι_genericPoint_vanishingIdeal_closure_singleton]

include k in
omit [X.Over (Spec (.of k))] in
theorem vertical_prime (cl : IsClosed {g (i : X)}) : ¬ IsDominant (onPrime g i) := by
  rw [prime_dominant_iff]
  intro e
  exact curve_generic_not_closed k (e ▸ cl)

include base in
theorem flat_vertical (cl : IsClosed {g (i : X)}) {M : LineBundleClass B}
    (rep : h.line F = pullback g M) : row h i F = 0 := by
  have z : horizontalDegree (onPrime g i) = 0 := by
    simp [horizontalDegree, vertical_prime (k := k) cl]
  change h.pairing (primeDiv i) _ = _
  rw [fiber_pairing h base rep, fiberDegree_prime, z, Nat.cast_zero, zero_mul]

include base h in
/-- An effective vertical divisor has all its components over closed points. -/
theorem closed_of_fiberDegree_zero (amp : ∃ L : LineBundleClass B, L.IsAmple)
    (eff : ∀ i, 0 ≤ D i) (zero : fiberDegree g D = 0) (hi : i ∈ D.support) :
    IsClosed {g (i : X)} := by
  apply Scheme.isClosed_singleton_of_ne_genericPoint
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  intro eq
  let _ := curveOver k i
  have := h.prime_curve i
  have := (prime_dominant_iff g i).mpr eq
  have over : onPrime g i ≫ B ↘ Spec (.of k) = (prime i).subscheme ↘ Spec (.of k) := by
    rw [onPrime, Category.assoc, base]
    rfl
  have := over_curve_finite _ over
  obtain ⟨M, a⟩ := amp
  have p := Ample.positive (onPrime g i) k a
  rw [intersectionNumber_def, curve_degree_formula _ over] at p
  have deg : 0 < (horizontalDegree (onPrime g i) : ℤ) := by
    apply (Int.natCast_nonneg _).lt_of_ne
    rintro e
    rw [← e, zero_mul] at p
    contradiction
  rw [fiberDegree_sum] at zero
  exact (Finset.sum_pos' (fun t _ ↦ mul_nonneg (eff t) (Int.natCast_nonneg
    (horizontalDegree (onPrime g t)))) ⟨i, hi,
      mul_pos ((eff i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm) deg⟩).ne' zero

variable [IsNormalScheme B] [IsDominant g]

theorem closed_fiber {b : B} (cl : IsClosed {b})
    (conn : _root_.IsPreconnected (g ⁻¹' {b})) :
    ∃ (F : SchemeWeilDivisor X) (M : LineBundleClass B), h.line F = pullback g M ∧
      eulerDegree k M = (B ↘ Spec (.of k)).residueDegree b ∧
      (∀ i, 0 ≤ F i) ∧ (∀ i : CodimensionOnePoint X, i ∈ F.support ↔ g i = b) ∧ Linked h F ∧
      g ⁻¹' {b} = ⋃ i : F.support, ((prime i.val).support : Set X) := by
  have := h.integral
  have := h.proper
  have := h.regularScheme
  have := h.factorial
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let j : CodimensionOnePoint B := ⟨b, closed_codim k cl⟩
  obtain ⟨c, deg⟩ := closed_cartier k j
  have supp : ((prime j).support : Set B) = {b} := by
    rw [prime, coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk]
    exact cl.closure_eq
  have miss : g (genericPoint X) ∉ (prime j).support := by
    change g _ ∉ ((prime j).support : Set B)
    rw [g.genericPoint_eq_of_isDominant, supp, Set.mem_singleton_iff]
    intro eq
    exact curve_generic_not_closed k (eq.symm ▸ cl)
  have e := c.comap_of_isIntegral g miss
  have hs : (((prime j).comap g).support : Set X) = g ⁻¹' {b} := by
    rw [support_comap]
    exact congrArg (g ⁻¹' ·) supp
  refine ⟨e.toCartierDivisor.toWeilDivisor, (mk c.toInvertibleSheaf)⁻¹, ?_, deg,
    fun i ↦ (isEffective_iff_toWeilDivisor_nonneg _).mp e.isEffective_toCartierDivisor i,
    fun i ↦ ?_, linked_cartier h e (hs.symm ▸ conn), hs.symm.trans (cartier_union h e)⟩
  · apply Additive.ofMul.injective
    rw [← h.line_compat, weilToLineBundleClassHom_toWeilDivisor,
      e.toLineBundleClass_toCartierDivisor, pullback_inv, c.pullback_mk_toInvertibleSheaf e]
  rw [Finsupp.mem_support_iff, h.coeff_support e]
  change (i : X) ∈ (((prime j).comap g).support : Set X) ↔ _
  rw [hs]
  rfl

end Surfaces.Eff
