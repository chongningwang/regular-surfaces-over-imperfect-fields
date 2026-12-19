/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurvePull
public import Surfaces.Eff.MovingFiber

/-! # Multiplicity one on a relatively minimal ruling

Adjunction over the residue field forces the unique vertical prime to
be the entire fiber. Thus the two valuations agree on the base field.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X B : Scheme.{u}} [X.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] [B.IsCurveOver k]

theorem codim_closed (k : Type u) [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))]
    [B.IsCurveOver k] (j : CodimensionOnePoint B) : IsClosed {(j : B)} :=
  TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
    (Scheme.IsCurveOver.coheight_le_one (k := k) (X := B)) j.property

theorem primeDiv_eq_ofPoint (j : CodimensionOnePoint B) : primeDiv j = WeilDivisor.ofPoint j := by
  apply Finsupp.ext
  intro l
  by_cases e : l = j
  · subst l
    exact Finsupp.single_eq_same.trans (WeilDivisor.coeff_ofPoint_self j).symm
  exact (Finsupp.single_eq_of_ne e).trans (WeilDivisor.coeff_ofPoint_of_ne e).symm

theorem base_point_degree (k : Type u) [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))]
    (j : CodimensionOnePoint B) :
    baseDegree k (primeDiv j) = (B ↘ Spec (.of k)).residueDegree j :=
  by rw [primeDiv_eq_ofPoint, baseDegree, SchemeWeilDivisor.relativeDegree_ofPoint]

theorem base_point_pos (k : Type u) [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))]
    [B.IsCurveOver k] (j : CodimensionOnePoint B) : 0 < baseDegree k (primeDiv j) := by
  rw [base_point_degree]
  exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero
    ((B ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed (codim_closed k j)))

variable [IsIntegral X] [IsNoetherian X] {h : RegularSurface k X}
  {F K : SchemeWeilDivisor X} {r : NegativeRuling k X K}

namespace CurvePull

variable [IsNoetherian B] {g : X ⟶ B} [IsDominant g] {j : CodimensionOnePoint B}
  (c : CurvePull h g (primeDiv j) F)

include c

theorem full (over : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k)) :
    FullFiber h g F (baseDegree k (primeDiv j)) :=
  ⟨base_point_pos k j, c.effective (show 0 ≤ primeDiv j from Finsupp.single_nonneg.mpr zero_le_one),
    c.vertical, c.projection over⟩

theorem support (i : CodimensionOnePoint X) : i ∈ F.support ↔ g i = j := by
  rw [Finsupp.mem_support_iff]
  constructor
  · intro hi
    rcases generic_or_closed k (g i) with gen | cl
    · exact (hi (c.horizontal i gen)).elim
    let b : CodimensionOnePoint B := ⟨_, closed_codim k cl⟩
    obtain ⟨e, -, eq, -⟩ := c.special i b rfl
    have : b = j := by
      by_contra ne
      rw [eq, primeDiv, Finsupp.single_eq_of_ne ne, mul_zero] at hi
      contradiction
    exact congrArg Subtype.val this
  intro ij
  obtain ⟨e, pos, eq, -⟩ := c.special i j ij
  rw [eq, primeDiv, Finsupp.single_eq_same, mul_one]
  exact pos.ne'

end CurvePull

theorem NegativeRuling.above (r : NegativeRuling k X K) (th : h.SerreTheory K)
    (j : CodimensionOnePoint r.B) : ∃ i : CodimensionOnePoint X, r.g i = j := by
  obtain ⟨F, c⟩ := curve_pull h r.g (primeDiv j)
  have neg := c.projection r.base K
  rw [r.degree th] at neg
  have ne : F ≠ 0 := by
    rintro rfl
    rw [map_zero] at neg
    have := base_point_pos k j
    omega
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ne
  exact ⟨i, (c.support i).mp hi⟩

namespace RelMinimal

variable (a : RelMinimal h r) (th : h.SerreTheory K) {i : CodimensionOnePoint X}
  {j : CodimensionOnePoint r.B} (ij : r.g i = j)

include a th ij

theorem whole_prime (c : CurvePull h r.g (primeDiv j) F) : F = primeDiv i := by
  have cl : IsClosed {r.g (i : X)} := ij.symm ▸ codim_closed k j
  have e : F = F i • primeDiv i := by
    rw [primeDiv, Finsupp.smul_single, smul_eq_mul, mul_one]
    apply Finsupp.ext
    intro l
    by_cases eq : l = i
    · simp [eq]
    exact (Finsupp.notMem_support_iff.mp (fun hl ↦ eq ((a.prime cl).2.2 l
      (((c.support l).mp hl).trans ij.symm)))).trans (Finsupp.single_eq_of_ne eq).symm
  have pos := ((c.full r.base).effective i).lt_of_ne
    (Finsupp.mem_support_iff.mp ((c.support i).mpr ij)).symm
  have deg : fiberDegree r.g (primeDiv i) = 0 := by
    simp [fiberDegree_prime, horizontalDegree, vertical_prime (k := k) cl]
  have div : 2 * baseDegree k (primeDiv j) ∣ h.pairing (primeDiv i) K := by
    rw [base_point_degree]
    apply canonical_parity th
    · intro l hl
      have eq : l = i := by simpa [primeDiv] using hl
      subst l
      exact fiber_divisibility r.base (codim_closed k j) ij
    intro l hl
    have eq : l = i := by simpa [primeDiv] using hl
    subst l
    exact a.orthogonal deg i cl
  have p := c.projection r.base K
  rw [r.degree th, h.pairing_comm, e, map_zsmul, LinearMap.smul_apply, smul_eq_mul] at p
  obtain ⟨m, hm⟩ := div
  have prod : F i * (-m) = 1 := by
    apply mul_right_cancel₀ (show 2 * baseDegree k (primeDiv j) ≠ 0 by
      have := base_point_pos k j
      omega)
    rw [hm] at p
    linear_combination -p
  have one := Int.eq_one_of_dvd_one pos.le (show F i ∣ 1 from ⟨_, prod.symm⟩)
  exact e.trans (by rw [one, one_smul])

theorem order_eq (z : r.B.functionField) :
    X.ord (r.g.functionFieldMap.hom z) (i : X) = r.B.ord z (j : r.B) := by
  obtain ⟨F, c⟩ := curve_pull h r.g (primeDiv j)
  obtain ⟨e, -, he, eq⟩ := c.special i j ij
  rw [a.whole_prime th ij c, primeDiv, primeDiv, Finsupp.single_eq_same,
    Finsupp.single_eq_same, mul_one] at he
  rw [eq, ← he, one_mul]

end RelMinimal

end Surfaces.Eff
