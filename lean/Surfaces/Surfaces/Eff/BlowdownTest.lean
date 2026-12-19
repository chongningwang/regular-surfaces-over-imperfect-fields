/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NegativeCurve

/-! # Negative tests and numerically trivial bundles under blowdown

The pushforward of the effective test stays strictly positive on curves.
A divisor orthogonal to the exceptional curve equals the pullback of
its pushforward in the Picard group.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A B : Model k} (s : Model.Step A B)
  {H D : SchemeWeilDivisor A.X} {J : SchemeWeilDivisor B.X}

include s

theorem push_degree (t : CodimensionOnePoint B.X) :
    ∃ a : ℤ, 0 ≤ a ∧ ∀ D : SchemeWeilDivisor A.X,
      row B.regular t (s.data.push D) =
        row A.regular (s.data.strict t) D + a * row A.regular s.data.e D := by
  obtain ⟨a, rep⟩ := s.data.total t
  refine ⟨a, ?_, fun D ↦ ?_⟩
  · have orth := s.data.contracted.zero rep
    unfold row at orth
    rw [map_add, pairing_single, pairing_single, one_mul, one_mul, one_mul,
      exceptional_self A.regular _ s.data.first] at orth
    have pos := A.regular.weight_positive s.data.e
    have := (A.regular.entry_facts (s.data.separate t).symm).2
    by_contra! neg
    exact (add_pos_of_nonneg_of_pos this (mul_pos_of_neg_of_neg neg
      (neg_neg_of_pos pos))).ne' orth
  rw [row, pairing_comm, ← s.data.projection _ rep, pairing_comm,
    map_add, LinearMap.add_apply]
  congr 1
  rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_one]

theorem discrepancy_degree (H : SchemeWeilDivisor A.X) :
    A.regular.pairing A.K H = B.regular.pairing B.K (s.data.push H) +
      row A.regular s.data.e H := by
  obtain ⟨L, rep, -⟩ := s.data.lift B.K
  obtain ⟨a, eq⟩ := s.canonical L rep
  have e := s.data.discrepancy A.serre (s.data.contracted.zero rep) eq
  rw [e] at eq
  rw [A.regular.pairing_congr eq, map_add, LinearMap.add_apply, pairing_comm,
    s.data.projection _ rep, pairing_comm]

theorem push_test (t : NegativeTest A.regular A.K H) :
    NegativeTest B.regular B.K (s.data.push H) := by
  refine ⟨fun j ↦ t.effective (s.data.strict j), fun j ↦ ?_, ?_⟩
  · obtain ⟨a, pos, eq⟩ := push_degree s j
    rw [eq]
    exact add_pos_of_pos_of_nonneg (t.positive _) (mul_nonneg pos (t.positive _).le)
  have neg := t.negative
  rw [discrepancy_degree s] at neg
  have := t.positive s.data.e
  omega

theorem equal_of_push (eq : s.data.push D = s.data.push H)
    (row_eq : row A.regular s.data.e D = row A.regular s.data.e H) : D = H := by
  have zero : D - H = Finsupp.single s.data.e ((D - H) s.data.e) := by
    apply Finsupp.ext
    intro i
    rcases s.data.cover i with rfl | ⟨t, rfl⟩
    · simp
    rw [Finsupp.single_eq_of_ne (s.data.separate t), Finsupp.sub_apply, sub_eq_zero]
    exact DFunLike.congr_fun eq t
  have flat : row A.regular s.data.e (D - H) = 0 := by rw [map_sub, row_eq, sub_self]
  rw [zero, row, pairing_single, one_mul, exceptional_self A.regular _ s.data.first] at flat
  have z := (mul_eq_zero.mp flat).resolve_right
    (neg_neg_of_pos (A.regular.weight_positive _)).ne
  exact sub_eq_zero.mp (zero.trans (by rw [z, Finsupp.single_zero]))

theorem blowdown_descent {L : LineBundleClass A.X} (num : NumTrivial k A.X L) :
    ∃ M : LineBundleClass B.X, NumTrivial k B.X M ∧ L = pullback s.f M := by
  obtain ⟨D, rfl⟩ := A.regular.line_surjective L
  have flat := (numTrivial_rows A.regular).mp num
  refine ⟨B.regular.line (s.data.push D), (numTrivial_rows B.regular).mpr (fun j ↦ ?_), ?_⟩
  · obtain ⟨a, -, eq⟩ := push_degree s j
    rw [eq, flat, flat, mul_zero, add_zero]
  obtain ⟨H, rep, push⟩ := s.data.lift (s.data.push D)
  have e := equal_of_push s push ((s.data.contracted.zero rep).trans (flat _).symm)
  exact e ▸ rep

omit s in
theorem run_descent (run : A.Reaches B) {L : LineBundleClass A.X}
    (num : NumTrivial k A.X L) :
    ∃ (f : A.X ⟶ B.X) (M : LineBundleClass B.X), IsModification f ∧
      f ≫ B.X ↘ Spec (.of k) = A.X ↘ Spec (.of k) ∧ NumTrivial k B.X M ∧ L = pullback f M := by
  induction run with
  | refl => exact ⟨𝟙 _, L, inferInstance, Category.id_comp _, num, (pullback_id L).symm⟩
  | @tail Z T _ step ih =>
    obtain ⟨g, N, modif, comm, n, e⟩ := ih
    obtain ⟨s⟩ := step
    have := s.over
    have := s.modification
    obtain ⟨M, m, eq⟩ := blowdown_descent s n
    exact ⟨g ≫ s.f, M, inferInstance, by rw [Category.assoc, HomIsOver.comp_over, comm],
      m, by rw [e, eq, pullback_comp]⟩

end Surfaces.Eff
