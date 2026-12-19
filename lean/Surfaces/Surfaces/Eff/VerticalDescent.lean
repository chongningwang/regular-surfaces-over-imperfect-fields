/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ClosedFiber

/-! # Descent of vertical divisor classes

Group the components over each closed point before applying the
integral-multiple lemma. No section or smoothness assumption enters.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X B : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {D K : SchemeWeilDivisor X}

theorem line_zsmul (D : SchemeWeilDivisor X) (n : ℤ) : h.line (n • D) = h.line D ^ n := by
  induction n using Int.induction_on with
  | zero => rw [zero_smul, h.line_zero, zpow_zero]
  | succ n ih => rw [add_smul, one_smul, h.line_add, ih, zpow_add, zpow_one]
  | pred n ih => rw [sub_smul, one_smul, line_sub, ih, zpow_sub, zpow_one, div_eq_mul_inv]

theorem pullback_sum {ι : Type*} (g : X ⟶ B) (s : Finset ι)
    (A : ι → SchemeWeilDivisor X)
    (each : ∀ b ∈ s, ∃ M, h.line (A b) = pullback g M) :
    ∃ M, h.line (∑ b ∈ s, A b) = pullback g M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by rw [Finset.sum_empty, h.line_zero, pullback_one]⟩
  | @insert i s hi ih =>
    obtain ⟨N, e⟩ := each i (Finset.mem_insert_self ..)
    obtain ⟨M, f⟩ := ih (fun b hb ↦ each b (Finset.mem_insert_of_mem hb))
    exact ⟨N * M, by rw [Finset.sum_insert hi, h.line_add, e, f, pullback_mul]⟩

variable {g : X ⟶ B} {b : B}

/-- Components over different closed points are orthogonal. -/
theorem entry_separate {i j : CodimensionOnePoint X}
    (ci : IsClosed {g (i : X)}) (cj : IsClosed {g (j : X)}) (ne : g i ≠ g j) :
    h.entry i j = 0 := by
  have n : i ≠ j := fun e ↦ ne (e ▸ rfl)
  refine le_antisymm (le_of_not_gt fun pos ↦ ?_) (h.entry_facts n).2
  exact ne (((contracted_specialization h g n cj pos).mem_closed ci rfl :
    g j = g i).symm)

open Classical in
theorem flat_part (cl : IsClosed {b})
    (vert : ∀ i ∈ D.support, IsClosed {g (i : X)})
    (flat : ∀ i : CodimensionOnePoint X, IsClosed {g (i : X)} → row h i D = 0)
    {i : CodimensionOnePoint X} (atb : g i = b) :
    row h i (D.filter (fun j ↦ g j = b)) = 0 := by
  let p : CodimensionOnePoint X → Prop := fun j ↦ g j = b
  have ci : IsClosed {g (i : X)} := atb.symm ▸ cl
  have z : row h i (D.filter (fun j ↦ ¬ p j)) = 0 := by
    rw [row_eq_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finsupp.support_filter, Finset.mem_filter] at hj
    rw [entry_separate h (vert j hj.1) ci (fun e ↦ hj.2 (e.trans atb)), mul_zero]
  have eq := congrArg (row h i) (Finsupp.filter_add_filter_not D p)
  rw [map_add, z, add_zero, flat i ci] at eq
  exact eq

variable [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsNormalScheme B] [IsDominant g]
  (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k)) (th : h.SerreTheory K)
  (conic : fiberDegree g K = -2)
  (conn : ∀ b : B, IsClosed {b} → _root_.IsPreconnected (g ⁻¹' {b}))

include base th conic conn in
theorem vertical_multiple (cl : IsClosed {b})
    (over : ∀ i ∈ D.support, g i = b)
    (orth : ∀ i : CodimensionOnePoint X, g i = b → row h i D = 0) :
    ∃ (F : SchemeWeilDivisor X) (M : LineBundleClass B) (n : ℤ),
      h.line F = pullback g M ∧ eulerDegree k M = (B ↘ Spec (.of k)).residueDegree b ∧
      (∀ i, 0 ≤ F i) ∧ (∀ i : CodimensionOnePoint X, i ∈ F.support ↔ g i = b) ∧ D = n • F := by
  obtain ⟨F, M, rep, deg, pos, supp, linked, -⟩ := closed_fiber h cl (conn b cl)
  have flat (i) (hi : i ∈ F.support) : row h i F = 0 :=
    flat_vertical h base (((supp i).mp hi).symm ▸ cl) rep
  have can : h.pairing F K = -2 * ((B ↘ Spec (.of k)).residueDegree b : ℤ) := by
    rw [h.pairing_comm, fiber_pairing h base rep, conic, deg]
  have hd := (B ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed cl
  obtain ⟨n, eq⟩ := linked.multiple th pos flat can (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hd))
    (fun i hi ↦ fiber_divisibility base cl ((supp i).mp hi))
    (D := D) (fun i hi ↦ (supp i).mpr (over i hi)) (fun i hi ↦ orth i ((supp i).mp hi))
  exact ⟨F, M, n, rep, deg, pos, supp, eq⟩

include base th conic conn in
theorem vertical_part (cl : IsClosed {b})
    (over : ∀ i ∈ D.support, g i = b)
    (orth : ∀ i : CodimensionOnePoint X, g i = b → row h i D = 0) :
    ∃ M, h.line D = pullback g M := by
  obtain ⟨F, M, n, rep, -, -, -, eq⟩ := vertical_multiple h base th conic conn cl over orth
  exact ⟨M ^ n, by rw [eq, line_zsmul, rep, pullback_zpow]⟩

include base th conic conn in
theorem vertical_descent (vert : ∀ i ∈ D.support, IsClosed {g (i : X)})
    (flat : ∀ i : CodimensionOnePoint X, IsClosed {g (i : X)} → row h i D = 0) :
    ∃ M, h.line D = pullback g M := by
  classical
  let s := D.support.image (fun i : CodimensionOnePoint X ↦ g i)
  let A (b : B) := D.filter (fun j : CodimensionOnePoint X ↦ g j = b)
  have dec : D = ∑ b ∈ s, A b := by
    apply Finsupp.ext
    intro i
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (g i)]
    · simp [A]
    · intro b _ ne
      exact Finsupp.filter_apply_neg _ D ne.symm
    · intro out
      unfold A
      rw [Finsupp.filter_apply, ite_eq_left rfl]
      exact Finsupp.notMem_support_iff.mp (fun hi ↦ out (Finset.mem_image_of_mem _ hi))
  rw [dec]
  apply pullback_sum h g s A
  intro b hb
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  apply vertical_part h base th conic conn (vert j hj) _
    (fun _ hi ↦ flat_part h (vert j hj) vert flat hi)
  intro i hi
  rw [Finsupp.support_filter, Finset.mem_filter] at hi
  exact hi.2


include base th conic conn in
/-- Descent for a ruling of canonical degree minus two. The base and the
surface need not be smooth over the ground field. -/
theorem conic_descent (amp : ∃ a : LineBundleClass B, a.IsAmple)
    {L : LineBundleClass X} (num : NumTrivial k X L) : ∃ M, L = pullback g M := by
  have := Scheme.IsCurveOver.isNoetherian k B
  obtain ⟨b, _, cl⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := B))
  obtain ⟨F, M, rep, deg, -, supp, -⟩ := closed_fiber h cl (conn b cl)
  have pos : 0 < eulerDegree k M := deg.symm ▸ Int.natCast_pos.mpr
    (Nat.pos_of_ne_zero ((B ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed cl))
  have vert : fiberDegree g F = 0 := fiberDegree_vertical g fun i hi ↦
    vertical_prime (k := k) (((supp i).mp hi).symm ▸ cl)
  obtain ⟨D, n, eff, zero, eq⟩ := vertical_twist h base th rep pos vert (by omega) num
  have flat (i : CodimensionOnePoint X) (ci : IsClosed {g (i : X)}) : row h i D = 0 := by
    obtain ⟨A, a⟩ := h.line_surjective L
    obtain ⟨H, e⟩ := h.line_surjective (pullback g (M ^ n))
    have he : h.line D = h.line (A + H) := by rw [eq, h.line_add, a, e]
    have z := (numTrivial_rows h (A := A)).mp (a.symm ▸ num) i
    rw [row, h.pairing_comm, h.pairing_congr he, h.pairing_comm]
    change row h i (A + H) = _
    rw [map_add, z, flat_vertical h base ci e, add_zero]
  obtain ⟨N, hn⟩ := vertical_descent h base th conic conn
    (fun _ hi ↦ closed_of_fiberDegree_zero h base amp eff zero hi) flat
  refine ⟨N * (M ^ n)⁻¹, ?_⟩
  rw [pullback_mul, pullback_inv, ← hn, eq, mul_inv_cancel_right]

end Surfaces.Eff
