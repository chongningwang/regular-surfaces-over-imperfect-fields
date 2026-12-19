/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.VerticalDescent
public import Surfaces.Eff.DegreeZero
public import Surfaces.Eff.ContractionH0
public import TauCeti.AlgebraicGeometry.LineBundle.HighDegree

/-! # Canonical degree of a negative ruling

For a contraction to a normal curve the Euler characteristic of a base
twist is bounded above by its number of sections. Comparing the quadratic
surface formula with the curve formula bounds the negative fiber degree.
Parity over a single closed point then forces degree minus two.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules

variable {k : Type u} [Field k] {X B : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) [B.Over (Spec (.of k))] [B.IsCurveOver k] {g : X ⟶ B}
  (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))
  {K D F : SchemeWeilDivisor X} {M : LineBundleClass B}
  (th : h.SerreTheory K) (neg : fiberDegree g K < 0)

include base th neg in
theorem chi_le_h0 (rep : h.line F = pullback g M) (pos : 0 < eulerDegree k M)
    (vert : fiberDegree g D = 0) (L : InvertibleSheaf X) (e : h.line D = mk L) :
    chi k (h.line D) ≤ (Module.finrank k (Cohomology L.obj 0) : ℤ) := by
  obtain ⟨N, eq⟩ := mk_surjective (h.line (K - D))
  have zero : Module.finrank k (Cohomology N.obj 0) = 0 := by
    by_contra nz
    obtain ⟨A, eff, a⟩ := h.divisor_of_section N (Nat.pos_of_ne_zero nz)
    have deg := equal_fiberDegree h base rep pos (a.trans eq)
    rw [map_sub, vert, sub_zero] at deg
    exact neg.not_ge (deg ▸ fiberDegree_nonneg g eff)
  have dual := th.dual L N (by rw [← e, eq, ← h.line_add, add_sub_cancel]) 2 le_rfl
  rw [Nat.sub_self, zero] at dual
  rw [e, chi, eulerCharBelow_mk, Scheme.Modules.eulerCharBelow_succ,
    Scheme.Modules.eulerCharBelow_two, dual]
  simp

variable [IsNormalScheme B] [IsContraction g]

include base th neg in
theorem twist_upper (rep : h.line F = pullback g M) (pos : 0 < eulerDegree k M)
    (vert : fiberDegree g F = 0) (n : ℕ)
    (high : 2 * (Scheme.genus k B : ℤ) - 2 < n * eulerDegree k M) :
    chi k (h.line (n • F)) ≤ n * eulerDegree k M + 1 - (Scheme.genus k B : ℤ) := by
  have := h.integral
  have := Scheme.IsCurveOver.isNoetherian k B
  have (t : CodimensionOnePoint B) : IsDiscreteValuationRing (B.presheaf.stalk (t : B)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨L, eq⟩ := mk_surjective (M ^ n)
  have d : InvertibleSheaf.eulerDegree k L = n * eulerDegree k M := by
    rw [← eulerDegree_mk, eq, degree_pow]
  rw [Scheme.genus_def] at high ⊢
  have low := chi_le_h0 h base th neg rep pos (D := n • F)
    (by rw [map_nsmul, vert, smul_zero]) ((InvertibleSheaf.pullback g).obj L)
    (by rw [← pullback_mk, eq, line_nsmul, rep, pullback_pow])
  have bound := InvertibleSheaf.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus
    (Scheme.IsCurveOver.coheight_le_one (k := k)) (Scheme.IsCurveOver.isFunctionField (k := k))
    (exact_constants (descend_constants g base h.constants)) L (by rw [d]; exact high)
  rw [contraction_h0 g base, bound, d] at low
  exact low

include base th neg in
theorem canonical_degree_lower (rep : h.line F = pullback g M) (pos : 0 < eulerDegree k M)
    (vert : fiberDegree g F = 0) : -2 ≤ fiberDegree g K := by
  let c := chi k (1 : LineBundleClass X)
  let n := (2 * c).natAbs + 2 * Scheme.genus k B + 3
  have hn : 2 * (Scheme.genus k B : ℤ) - 2 < n * eulerDegree k M := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ eulerDegree k M by omega)
      (Int.natCast_nonneg n)
    unfold n at *
    omega
  have upper := twist_upper h base th neg rep pos vert n hn
  have rr := h.riemannRoch th.bounds th.dual (n • F)
  rw [map_nsmul h.pairing, LinearMap.smul_apply, nsmul_eq_mul, map_sub, map_nsmul,
    fiber_pairing h base rep F, vert, zero_mul, smul_zero, zero_sub, h.pairing_comm F K,
    fiber_pairing h base rep K] at rr
  by_contra! lt
  have hi : 3 ≤ -fiberDegree g K := by omega
  have a := mul_le_mul_of_nonneg_right hi pos.le
  rw [neg_mul] at a
  have b := mul_le_mul_of_nonneg_left a (Int.natCast_nonneg n)
  have r := mul_le_mul_of_nonneg_left (show 1 ≤ eulerDegree k M by omega) (Int.natCast_nonneg n)
  have l : -(2 * c) + 2 < (n : ℤ) := by unfold n; omega
  unfold c at l
  linarith


include base th neg in
/-- Adjunction rules out the remaining odd degree. -/
theorem canonical_fiber_degree
    (conn : ∀ b : B, IsClosed {b} → _root_.IsPreconnected (g ⁻¹' {b})) :
    fiberDegree g K = -2 := by
  have := Scheme.IsCurveOver.isNoetherian k B
  obtain ⟨b, _, cl⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := B))
  obtain ⟨F, M, rep, deg, -, supp, -⟩ := closed_fiber h cl (conn b cl)
  have pos := Int.natCast_pos.mpr (Nat.pos_of_ne_zero
    ((B ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed cl))
  have vert : fiberDegree g F = 0 := fiberDegree_vertical g fun i hi ↦
    vertical_prime (k := k) (((supp i).mp hi).symm ▸ cl)
  have lower := canonical_degree_lower h base th neg rep (deg.symm ▸ pos) vert
  have dv := canonical_parity (D := F) (d := ((B ↘ Spec (.of k)).residueDegree b : ℤ)) th
    (fun i hi ↦ fiber_divisibility base cl ((supp i).mp hi))
    (fun i hi ↦ flat_vertical h base (((supp i).mp hi).symm ▸ cl) rep)
  rw [h.pairing_comm F K, fiber_pairing h base rep, deg,
    mul_dvd_mul_iff_right pos.ne'] at dv
  omega

end Surfaces.Eff
