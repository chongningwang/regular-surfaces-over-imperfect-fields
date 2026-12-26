/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.KoszulComparison
import all Surfaces.Geonormal.KoszulComparison
import all Surfaces.Geonormal.FirstGradedPiece
import all Surfaces.Geonormal.SliceDescent

/-! # The rank-one hypersurface bound in Theorem 8.3 -/

public section
noncomputable section

namespace Surfaces.Geonormal.Taylor

universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] [IsLocalRing R]
  [IsNoetherianRing R] {s g : ℕ} (S : Slice K R (Fin 2) (2 * s)) {t : R}

open MvPowerSeries IsLocalRing

/-- Read off the coefficient of y in the conormal basis. -/
theorem Slice.y_coeff {a : R}
    (h : a * S.v (.inr 1) ∈ Ideal.span {S.v (.inr 0), S.v (.inl ())}) : a ∈ S.J := by
  obtain ⟨b, c, e⟩ := Ideal.mem_span_pair.mp h
  let f : Unit ⊕ Fin 2 → R := Sum.elim (fun _ ↦ -c) (fun i ↦ if i = 0 then -b else a)
  have rel : ∑ i, f i * S.v i ∈ S.J ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two]
    simp only [f, Sum.elim_inl, Sum.elim_inr, ite_true, one_ne_zero, ite_false, neg_mul, ← e]
    convert (S.J ^ 2).zero_mem using 1
    abel
  simpa [f] using S.linear_relation f rel (.inr 1)

/-- Only the first graded piece and the parameter on the completed axis are needed. -/
theorem Slice.rankOne_independent (ht : S.φ parameter = algebraMap R (Hat R) t) :
    LinearIndependent K (fun i : Fin s ↦
      Ideal.Quotient.mkₐ K (Ideal.span {S.v (.inr 0), S.v (.inl ())})
        (t ^ (s + i.val) * S.v (.inr 1))) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  simp only [← map_smul, ← map_sum] at ha
  have h : (∑ j : Fin s, a j • t ^ (s + j.val)) ∈ S.J := by
    apply S.y_coeff
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc]
    exact Ideal.Quotient.eq_zero_iff_mem.mp ha
  let z : Ambient (Fin 2) K := ∑ j : Fin s, a j • parameter ^ (s + j.val)
  have hz : S.φ z ∈ sliceIdeal S.φ (2 * s) ^ 1 := by
    have hc := S.contract 1
    rw [pow_one S.J] at hc
    rw [← hc, Ideal.mem_comap] at h
    simpa only [z, map_sum, map_smul, map_pow, ht, AlgHom.commutes, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply K R (Hat R)] using h
  have hc := (pullback S.φ _ S.onto S.ker (by decide : 1 ≤ 2)).mp hz
  rw [pow_one, axis_mem, PowerSeries.X_pow_dvd_iff] at hc
  have hi := hc (s + i.val) (by omega)
  simpa [z, map_smul, axis_parameter, PowerSeries.coeff_X_pow, Fin.ext_iff.symm] using hi

open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData

/-- A cover by normal affine domains trivializing the ideal. -/
def NormalCharts {W : Scheme.{u}} (L : W.IdealSheafData) : Prop :=
  ∀ x : W, ∃ V : W.affineOpens, x ∈ V.val ∧ IsDomain Γ(W, V.val) ∧
    IsIntegrallyClosed Γ(W, V.val) ∧ ∃ u, L.ideal V = Ideal.span {u}

theorem NormalCharts.square {W : Scheme.{u}} {L : W.IdealSheafData} (charts : NormalCharts L)
    {z : Γ(W, ⊤)} (h : z ^ 2 ∈ ((L ^ 2) ^ 2).sections ⊤) : z ∈ (L ^ 2).sections ⊤ := by
  apply mem_sections_of_forall_exists
  intro x _
  obtain ⟨V, hx, dom, norm, u, hu⟩ := charts x
  refine ⟨V.val, V.val.leTop, hx, ?_⟩
  have hv := map_mem_ideal h V V.val.leTop
  rw [map_pow, ideal_pow, Pi.pow_apply, ideal_pow, Pi.pow_apply, hu,
    Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)] at hv
  rw [sections_eq_ideal, ideal_pow, Pi.pow_apply, hu, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact hv

/-- Descend the normalized quadratic equation from the completion. -/
theorem Slice.rankOne_cube (f : Fin 1 → MvPowerSeries (Fin 2) K)
    (eq : RingHom.ker S.φ ⊔ cut (2 * s) ^ 3 =
      Ideal.span (Set.range (includeFiber ∘ f)) ⊔ cut (2 * s) ^ 3)
    (quad : X 1 ^ 2 - f 0 ∈ maximalIdeal _ ^ 3) : S.v (.inr 1) ^ 2 ∈ S.J ^ 3 := by
  have le : Ideal.map includeFiber (maximalIdeal (MvPowerSeries (Fin 2) K)) ≤ cut (2 * s) := by
    rw [maximalIdeal_eq_span_range_X, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change includeFiber (X i) ∈ cut (2 * s)
    rw [includeFiber_X]
    exact gen_mem _ (.inr i)
  have h : includeFiber (X 1 ^ 2 - f 0) ∈ cut (2 * s) ^ 3 := by
    apply Ideal.pow_right_mono le 3
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ quad
  rw [map_sub, map_pow, includeFiber_X] at h
  have m : (gen (2 * s) (.inr 1) : Ambient (Fin 2) K) ^ 2 ∈
      RingHom.ker S.φ ⊔ cut (2 * s) ^ 3 := by
    rw [eq]
    exact Submodule.mem_sup.mpr ⟨_, Ideal.subset_span ⟨0, rfl⟩, _, h, add_sub_cancel _ _⟩
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp m
  rw [← S.contract, Ideal.mem_comap, map_pow, S.lifts, ← map_pow, ← e, map_add,
    RingHom.mem_ker.mp ha, zero_add]
  unfold sliceIdeal
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hb

/-- The rank-one bound with the Koszul sequence for x and t^(2s). -/
theorem Slice.rankOne_genus (ht : S.φ parameter = algebraMap R (Hat R) t)
    (htn : S.v (.inl ()) = t ^ (2 * s))
    (f : Fin 1 → MvPowerSeries (Fin 2) K)
    (eq : RingHom.ker S.φ ⊔ cut (2 * s) ^ 3 =
      Ideal.span (Set.range (includeFiber ∘ f)) ⊔ cut (2 * s) ^ 3)
    (quad : X 1 ^ 2 - f 0 ∈ maximalIdeal _ ^ 3)
    (d : KoszulData K S.J (S.generator (.inr 0)) (S.generator (.inl ())) g)
    (charts : NormalCharts d.L) : s ≤ g := by
  let _ := d.overK
  let z := t ^ s * S.v (.inr 1)
  have hz : z ^ 2 ∈ (S.J ^ 2) ^ 2 := by
    rw [← pow_mul, show 2 * 2 = 1 + 3 by decide, pow_add, pow_one]
    rw [show z ^ 2 = S.v (.inl ()) * S.v (.inr 1) ^ 2 by
      unfold z; rw [htn, mul_pow, ← pow_mul, Nat.mul_comm s 2]]
    exact Ideal.mul_mem_mul (S.generator (.inl ())).property (S.rankOne_cube f eq quad)
  have sec : d.functions.e.symm z ∈ (d.L ^ 2).sections ⊤ := by
    apply charts.square
    rw [← map_pow]
    exact square_sections _ _ (square_sections _ _ d.lift) _ hz
  let I := Ideal.span {z}
  let P := Ideal.span {S.v (.inr 0), S.v (.inl ())}
  obtain ⟨fin, bound⟩ := d.bound I (by
    intro _ w hw
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hw
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ sec)
  let v : Fin s → layer K I P := fun i ↦
    ⟨Ideal.Quotient.mkₐ K P (t ^ (s + i.val) * S.v (.inr 1)), in_layer.mpr
      ⟨_, Ideal.mem_span_singleton.mpr ⟨t ^ i.val, by rw [pow_add]; unfold z; ac_rfl⟩, rfl⟩⟩
  have ind : LinearIndependent K v :=
    LinearIndependent.of_comp (layer K I P).subtype (S.rankOne_independent ht)
  have : Module.Finite K (layer K I P) := fin
  simpa only [Fintype.card_fin] using ind.fintype_card_le_finrank.trans bound

end Surfaces.Geonormal.Taylor
