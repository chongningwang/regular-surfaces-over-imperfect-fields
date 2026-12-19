/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Statements
public import TauCeti.AlgebraicGeometry.IntersectionNumber.FieldTower
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ProjectionFormula
public import Mathlib.Tactic.FieldSimp

/-! # Curve intersections for the red paper

Represent a rational Cartier class by a line bundle for a positive multiple.
All degrees use the specified ground field. The curve map can include normalization.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red

universe u

variable (k : Type u) [Field k] {X C : Scheme.{u}} [C.Over (Spec (.of k))]

/-- The degree test in the target agrees with TauCeti's intersection against a curve. -/
theorem testDegrees_iff_intersection [X.Over (Spec (.of k))] (ω : InvertibleSheaf X)
    (test : ℤ → Prop) :
    TestDegrees k X ω test ↔
      ∀ (Y : Scheme.{u}) [IsIntegral Y] [Y.Over (Spec (.of k))] (j : Y ⟶ X)
        [IsClosedImmersion j], Y ↘ Spec (.of k) = j ≫ (X ↘ Spec (.of k)) →
        topologicalKrullDim Y = 1 → test (intersectionNumber k j (mk ω)) := by
  simp only [TestDegrees, intersectionNumber_mk, InvertibleSheaf.eulerDegree_def,
    InvertibleSheaf.pullback_obj_obj]

/-- A presentation of a rational Cartier class by L = O(qD). -/
structure CartierMultiple (X : Scheme.{u}) where
  q : ℕ
  pos : 0 < q
  L : LineBundleClass X

namespace CartierMultiple

variable (i : C ⟶ X)

/-- Intersection on a curve over k, divided by the chosen Cartier multiple. -/
@[expose] noncomputable def degree (D : CartierMultiple X) : ℚ :=
  (intersectionNumber k i D.L : ℚ) / D.q

theorem clear (D : CartierMultiple X) :
    (D.q : ℚ) * D.degree k i = intersectionNumber k i D.L := by
  have hq : (D.q : ℚ) ≠ 0 := by exact_mod_cast D.pos.ne'
  exact mul_div_cancel₀ _ hq

section Closed

variable [IsIntegral C] [IsClosedImmersion i] {x : X ⟶ Spec (.of k)} [IsProper x]

/-- Independence of the choice of multiple when the two line bundles agree after
taking the cross powers. -/
theorem degree_eq (hi : C ↘ Spec (.of k) = i ≫ x) (hC : topologicalKrullDim C = 1)
    (D E : CartierMultiple X) (same : D.L ^ E.q = E.L ^ D.q) :
    D.degree k i = E.degree k i := by
  have power (L : LineBundleClass X) (n : ℕ) :
      intersectionNumber k i (L ^ n) = n * intersectionNumber k i L := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, intersectionNumber_mul_of_isClosedImmersion k i hi hC, ih]
      push_cast
      ring
  have eq := congrArg (intersectionNumber k i) same
  rw [power, power] at eq
  have hD : (D.q : ℚ) ≠ 0 := by exact_mod_cast D.pos.ne'
  have hE : (E.q : ℚ) ≠ 0 := by exact_mod_cast E.pos.ne'
  rw [degree, degree, div_eq_div_iff hD hE, mul_comm, mul_comm _ (D.q : ℚ)]
  exact_mod_cast eq

end Closed

section Tower

variable {k} {K : Type u} [Field K] [Algebra k K] [C.Over (Spec (.of K))]
  (tower : (C ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
    (C ↘ Spec (.of k)))

include tower

theorem degree_tower (D : CartierMultiple X) :
    D.degree k i = Module.finrank k K * D.degree K i := by
  rw [degree, degree, intersectionNumber_eq_finrank_mul i tower, Int.cast_mul,
    Int.cast_natCast, mul_div_assoc]

/-- The p-Cartier estimate in §4(a), with q = p. Take i to be the map from the
normalization, and K its constant field. No rational point on the curve is required. -/
theorem lower_bound (D : CartierMultiple X) (h : 0 < D.degree k i) :
    (Module.finrank k K : ℚ) / D.q ≤ D.degree k i := by
  rw [degree, intersectionNumber_eq_finrank_mul i tower, Int.cast_mul, Int.cast_natCast] at h ⊢
  have hpos := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr D.pos : (0 : ℚ) < D.q)).mp h
  have hn : (0 : ℚ) ≤ Module.finrank k K := Nat.cast_nonneg _
  have ht : (0 : ℚ) < intersectionNumber K i D.L := pos_of_mul_pos_right hpos hn
  have hi : 0 < intersectionNumber K i D.L := by exact_mod_cast ht
  have ho : (1 : ℚ) ≤ intersectionNumber K i D.L := by exact_mod_cast (show
    1 ≤ intersectionNumber K i D.L by omega)
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hn ho) (Nat.cast_nonneg _)

/-- The same estimate with denominators cleared, as used by FiberData.lower. -/
theorem lower_nat (L : LineBundleClass X) (h : 0 < intersectionNumber k i L) :
    Module.finrank k K ≤ (intersectionNumber k i L).toNat := by
  rw [intersectionNumber_eq_finrank_mul i tower] at h ⊢
  have hn : (0 : ℤ) ≤ Module.finrank k K := Int.natCast_nonneg _
  have ht := pos_of_mul_pos_right h hn
  have := le_mul_of_one_le_right hn (show 1 ≤ intersectionNumber K i L by omega)
  omega

end Tower

end CartierMultiple

end Surfaces.Red
