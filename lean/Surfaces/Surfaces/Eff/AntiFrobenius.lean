/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CyclotomicCharts

/-! # The kernel of Frobenius plus the identity near infinity -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj


namespace Elliptic

variable {k : Type} [Field k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

open WeierstrassCurve.Projective

private theorem vanishing [IsLocalRing R] {z : R} (hz : ¬ IsUnit z) {u : Rˣ} {p : ℕ}
    (hp : 1 < p) (he : z ^ p = u.val * z) : z = 0 := by
  have h : IsUnit (u.val - z ^ (p - 1)) := by
    have v : IsUnit (z ^ (p - 1) + (u.val - z ^ (p - 1))) := by
      rw [add_sub_cancel]
      exact u.isUnit
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add v).resolve_left
      (mt (isUnit_pow_iff (by omega : p - 1 ≠ 0)).mp hz)
  apply h.mul_right_eq_zero.mp
  rw [sub_mul, ← pow_succ, Nat.sub_add_cancel (by omega), he, sub_self]

variable {W : WeierstrassCurve k} [W.IsElliptic] [IsLocalRing R]
  {a : SpecOver k R ⟶ model W} {p : ℕ}

/-- A point with nonunit Z reducing to infinity and satisfying the
anti-Frobenius condition is the identity, including over nonreduced rings. -/
theorem At.infinity {x z : R} (ha : At a ![x, 1, z]) (hz : ¬ IsUnit z) (hp : 1 < p)
    (h : At a⁻¹ (fun j ↦ (![x, 1, z] j) ^ p)) : a = 1 := by
  let r := IsLocalRing.residue R
  have hzr : r z = 0 := not_ne_iff.mp (mt (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hz)
  have hxr : r x = 0 :=
    X_eq_zero_of_Z_eq_zero (ha.equation.map r) hzr
  have hy : IsUnit ((coeff W R).neg ![x, 1, z] 1) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change r _ ≠ 0
    simp [neg, negY, hzr, hxr]
  obtain ⟨u, e⟩ := (h.eq (ha.inv hy)).mp rfl
  have hx : ¬ IsUnit x := fun v ↦ (v.map r).ne_zero hxr
  exact ha.zero_iff.mpr ⟨vanishing (u := u) hx hp (congrFun e 0),
    vanishing (u := u) hz hp (congrFun e 2)⟩

omit [IsLocalRing R] in
/-- Away from infinity, fixed coordinates are literal affine equalities. -/
theorem At.affine_anti {x y : R} (ha : At a ![x, y, 1])
    (h : At a⁻¹ (fun j ↦ (![x, y, 1] j) ^ p)) :
    x ^ p = x ∧ y ^ p = (coeff W R).negY ![x, y, 1] := by
  have e := h.same (ha.inv (i := 2) isUnit_one) 2 (one_pow p) rfl
  exact ⟨congrFun e 0, congrFun e 1⟩

end Elliptic

end Surfaces.Eff
