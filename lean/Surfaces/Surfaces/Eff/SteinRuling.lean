/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Pencil

/-! # From a square-zero curve to a ruling

Only the curve case of Stein factorization is an input. A closed fiber
and the original prime are orthogonal isotropic classes. The equality
case of the index inequality transfers the sign of the canonical degree.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface LinearSystem

variable {k : Type u} [Field k] {X B : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K H F : SchemeWeilDivisor X} {i : CodimensionOnePoint X}

/-- Stein factorization of a nonconstant proper map to a target of
dimension at most one, with projectivity of the proper normal curve. -/
@[expose] def SteinCurve (k : Type u) [Field k] : Prop :=
  ∀ {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsIntegral X] [IsNormalScheme X] [IsProper (X ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))],
    topologicalKrullDim Y + 1 ≤ 2 → ¬ (Set.range f).Subsingleton →
    ∃ (B : Scheme.{u}) (_ : B.Over (Spec (.of k))) (g : X ⟶ B) (v : B ⟶ Y),
      B.IsCurveOver k ∧ IsNormalScheme B ∧ (∃ L : LineBundleClass B, L.IsAmple) ∧
      g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k) ∧ IsContraction g ∧
      (∀ b : B, IsClosed {b} → _root_.IsPreconnected (g ⁻¹' {b})) ∧ g ≫ v = f

theorem NegativeTest.transfer_sign (t : NegativeTest h K H) (th : h.SerreTheory K)
    (sq : h.entry i i = 0) (neg : row h i K < 0)
    (pos : 0 < h.pairing F H) (isotropic : h.pairing F F = 0)
    (orth : row h i F = 0) : h.pairing F K < 0 := by
  let a := h.pairing F H
  let b := row h i H
  let T := a • primeDiv i - b • F
  have pair (D) : h.pairing T D = a * row h i D - b * h.pairing F D := by
    simp only [T, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  have zero : h.pairing T H = 0 := by rw [pair]; unfold a b; ring
  have self : h.pairing T T = 0 := by
    rw [pair, show row h i T = h.pairing (primeDiv i) T from rfl, h.pairing_comm,
      h.pairing_comm F, pair, pair, row_prime, sq, h.pairing_comm F]
    change a * (_ - b * row h i F) - _ = _
    rw [orth, isotropic]
    ring
  have z := t.hodge_zero th zero self K
  rw [pair, sub_eq_zero] at z
  exact neg_of_mul_neg_right (z ▸ mul_neg_of_pos_of_neg pos neg : b * h.pairing F K < 0)
    (t.positive i).le

theorem vertical_negative [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsNormalScheme B]
    {g : X ⟶ B} [IsContraction g] (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))
    (conn : ∀ b : B, IsClosed {b} → _root_.IsPreconnected (g ⁻¹' {b}))
    (t : NegativeTest h K H) (th : h.SerreTheory K)
    (sq : h.entry i i = 0) (neg : row h i K < 0) (cl : IsClosed {g (i : X)}) :
    fiberDegree g K < 0 := by
  obtain ⟨F, M, rep, deg, eff, supp, -, -⟩ := closed_fiber h cl (conn _ cl)
  have ne : F ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨i, (supp i).mpr rfl⟩
  have pos := pair_pos h eff ne t.positive
  have isotropic : h.pairing F F = 0 := by
    rw [expand_left]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have cj : IsClosed {g (j : X)} := ((supp j).mp hj).symm ▸ cl
    rw [flat_vertical h base cj rep, mul_zero]
  have n := t.transfer_sign th sq neg pos isotropic (flat_vertical h base cl rep)
  rw [h.pairing_comm, fiber_pairing h base rep, deg] at n
  exact neg_of_mul_neg_left n (Int.natCast_nonneg _)

theorem stein_vertical (stein : SteinCurve k) (h : RegularSurface k X)
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    {f : X ⟶ Y} [f.IsOver (Spec (.of k))] {U : Y.Opens}
    (dim : topologicalKrullDim Y + 1 ≤ 2) (geom : f ⁻¹ᵁ U = outside (prime i)) :
    ∃ (B : Scheme.{u}) (_ : B.Over (Spec (.of k))) (g : X ⟶ B),
      B.IsCurveOver k ∧ IsNormalScheme B ∧ (∃ L : LineBundleClass B, L.IsAmple) ∧
      g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k) ∧ IsContraction g ∧
      (∀ b : B, IsClosed {b} → _root_.IsPreconnected (g ⁻¹' {b})) ∧ IsClosed {g (i : X)} := by
  have := h.integral
  have := h.regularScheme
  have := h.proper
  have mem : f (genericPoint X) ∈ U := by
    change genericPoint X ∈ f ⁻¹ᵁ U
    rw [geom]
    intro e
    have eq := (((prime_mem i _).mp e).antisymm (genericPoint_specializes _)).eq
    have one := i.property
    rw [eq, Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint] at one
    contradiction
  have out : f i ∉ U := by
    change (i : X) ∉ f ⁻¹ᵁ U
    rw [geom]
    exact fun e ↦ e ((prime_mem _ _).mpr (specializes_refl _))
  have nc : ¬ (Set.range f).Subsingleton := fun sub ↦ out
    ((sub (Set.mem_range_self (genericPoint X)) (Set.mem_range_self (i : X))) ▸ mem)
  obtain ⟨B, over', g, v, curve, normal, amp, base, contr, conn, fac⟩ := stein f dim nc
  have cl : IsClosed {g (i : X)} := by
    apply Scheme.isClosed_singleton_of_ne_genericPoint
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
    intro eq
    apply out
    rw [← fac, Scheme.Hom.comp_apply, eq]
    rw [← fac, Scheme.Hom.comp_apply] at mem
    exact ((genericPoint_specializes _).map v.continuous).mem_open U.isOpen mem
  exact ⟨B, over', g, curve, normal, amp, base, contr, conn, cl⟩

theorem square_zero_ruling (stein : SteinCurve k) (t : NegativeTest h K H)
    (th : h.SerreTheory K) (sq : h.entry i i = 0) (neg : row h i K < 0) :
    Nonempty (NegativeRuling k X K) := by
  obtain ⟨Y, over, f, U, proper, dim, comm, geom⟩ := pencil th sq neg
  obtain ⟨B, over', g, curve, normal, amp, base, contr, conn, cl⟩ :=
    stein_vertical stein h dim geom
  exact ⟨B, over', curve, normal, amp, g, base, contr, conn,
    vertical_negative base conn t th sq neg cl⟩

end Surfaces.Eff
