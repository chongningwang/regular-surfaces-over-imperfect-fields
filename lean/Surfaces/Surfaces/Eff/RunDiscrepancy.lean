/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootObstruction

/-! # Simultaneous descent of a line bundle and comparison of canonical classes
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A B : Model k}

/-- The comparison is on line bundles so we can pull back local root equations. -/
@[expose] def EffectiveDiscrepancy (A B : Model k) (g : A.X ⟶ B.X) : Prop :=
  ∃ Q, (∀ i, 0 ≤ Q i) ∧ A.regular.line A.K =
    pullback g (B.regular.line B.K) * A.regular.line Q

theorem step_discrepancy (s : Model.Step A B) : EffectiveDiscrepancy A B s.f := by
  obtain ⟨L, rep, -⟩ := s.data.lift B.K
  obtain ⟨a, eq⟩ := s.canonical L rep
  have e := s.data.discrepancy A.serre (s.data.contracted.zero rep) eq
  refine ⟨primeDiv s.data.e, fun i ↦ ?_, ?_⟩
  · by_cases hi : i = s.data.e
    · simp [primeDiv, hi]
    simp [primeDiv, hi]
  rw [e, A.regular.line_add, rep] at eq
  exact eq

theorem discrepancy_descent (run : A.Reaches B) {L : LineBundleClass A.X}
    (num : NumTrivial k A.X L) :
    ∃ (f : A.X ⟶ B.X) (M : LineBundleClass B.X), IsModification f ∧
      f ≫ B.X ↘ Spec (.of k) = A.X ↘ Spec (.of k) ∧ NumTrivial k B.X M ∧
      L = pullback f M ∧ EffectiveDiscrepancy A B f := by
  induction run with
  | refl =>
    refine ⟨𝟙 _, L, inferInstance, Category.id_comp _, num, (pullback_id L).symm,
      0, fun _ ↦ le_rfl, ?_⟩
    rw [pullback_id, A.regular.line_zero, mul_one]
  | @tail Z T _ step ih =>
    obtain ⟨g, N, modif, comm, n, e, P, pos, eq⟩ := ih
    obtain ⟨s⟩ := step
    have := s.over
    have := s.modification
    obtain ⟨M, m, rep⟩ := blowdown_descent s n
    obtain ⟨Q, eff, comp⟩ := step_discrepancy s
    obtain ⟨D, good, lift⟩ := pull_effective Z.regular A.regular g eff
    refine ⟨g ≫ s.f, M, inferInstance, by rw [Category.assoc, HomIsOver.comp_over, comm],
      m, by rw [e, rep, pullback_comp], D + P, fun i ↦ add_nonneg (good i) (pos i), ?_⟩
    rw [eq, comp, pullback_mul, pullback_comp, A.regular.line_add, lift, mul_assoc]

theorem EffectiveDiscrepancy.negative {g : A.X ⟶ B.X} (d : EffectiveDiscrepancy A B g)
    (m : ℕ) :
    ∃ Q, (∀ i, 0 ≤ Q i) ∧ pullback g (B.regular.line (m • (-B.K))) =
      A.regular.line (m • (-A.K + Q)) := by
  obtain ⟨Q, pos, eq⟩ := d
  refine ⟨Q, pos, ?_⟩
  rw [line_nsmul, line_nsmul, A.regular.line_add, line_neg, line_neg, eq,
    pullback_pow, pullback_inv]
  congr 1
  rw [mul_inv, mul_assoc, inv_mul_cancel, mul_one]

end Surfaces.Eff
