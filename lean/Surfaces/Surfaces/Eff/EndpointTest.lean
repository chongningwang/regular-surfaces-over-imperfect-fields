/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PrimeDegree

/-! # Testing a resolution of a rank-one endpoint

A negative curve with nonpositive square would have to be both
nonexceptional and of genus zero. Hence, in the presence of a
nonconstant map to a para-abelian variety, all prime squares on
the resolution are positive.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k F : Type u} [Field k] [Field F] {Y S : Scheme.{u}} [S.Over (Spec (.of F))]
  {s : RegularSurface F S} {μ : S ⟶ Y} [IsModification μ] [IsNoetherian Y]
  {K D : SchemeWeilDivisor S} {L : LineBundleClass Y}

theorem test_of_lift (amp : ∃ a : LineBundleClass Y, a.IsAmple)
    (eff : ∀ i, 0 ≤ D i) (lift : s.line (K + D) = pullback μ L)
    (neg : ∀ i : CodimensionOnePoint S, ¬ IsClosed {μ (i : S)} → row s i (K + D) < 0) :
    ∃ H, NegativeTest s K H := by
  obtain ⟨H, pos, ne, good⟩ := s.positive_section
  have out : ¬ Exceptional.Supported μ H := fun supp ↦ ne
    (exceptional_zero s amp supp pos (fun i _ ↦ (good i).le))
  unfold Exceptional.Supported at out
  push Not at out
  obtain ⟨i, hi, nc⟩ := out
  have n : s.pairing (K + D) H < 0 := by
    rw [s.pairing_comm, expand_left]
    apply Finset.sum_neg'
    · intro j _
      apply mul_nonpos_of_nonneg_of_nonpos (pos j)
      by_cases cl : IsClosed {μ (j : S)}
      · exact ((Exceptional.contracted (σ := μ) ⟨j, cl⟩).zero lift).le
      exact (neg j cl).le
    exact ⟨i, hi, mul_neg_of_pos_of_neg ((pos i).lt_of_ne
      (Finsupp.mem_support_iff.mp hi).symm) (neg i nc)⟩
  rw [map_add, LinearMap.add_apply] at n
  have := pair_nonneg s eff (fun i ↦ (good i).le)
  exact ⟨H, pos, good, by omega⟩

variable {A : Model k} [IsIntegral Y] [IsNormalScheme Y]
  [Y.Over (Spec (.of F))] [IsProper (Y ↘ Spec (.of F))]
  {u : Y ⟶ A.X} [IsIntegralHom u] [IsDominant u]
  {R : Desingularization (Y ↘ Spec (.of F))}

theorem PositiveEnd.after (pt : PositiveEnd A) (nt : ¬ TrivialAlbanese k A.X)
    (v : Spec (.of F) ⟶ Spec (.of k))
    (comm : u ≫ (A.X ↘ Spec (.of k)) = (Y ↘ Spec (.of F)) ≫ v)
    (amp : ∃ a : LineBundleClass Y, a.IsAmple) (min : R.Minimal)
    {Ω : InvertibleSheaf R.Y} (can : IsCanonical F R.Y Ω) {K D : SchemeWeilDivisor R.Y}
    (rep : R.regular.line K = mk Ω) (eff : ∀ i, 0 ≤ D i)
    (lift : R.regular.line (K + D) = pullback R.σ (pullback u (A.regular.line A.K))) :
    (∃ H, NegativeTest R.regular K H) ∧ PositivePrimes R.regular ∧
      (∀ i : CodimensionOnePoint R.Y, weight F i ≤ (curveGenus F i : ℤ)) ∧
      (∀ i, row R.regular i (K + D) < 0) := by
  let β := Y ↘ Spec (.of F)
  have square : (R.σ ≫ u) ≫ (A.X ↘ Spec (.of k)) = (R.Y ↘ Spec (.of F)) ≫ v := by
    rw [Category.assoc, comm, ← Category.assoc, R.comm]
    rfl
  obtain ⟨H, t⟩ := test_of_lift amp eff lift
    (fun _ nc ↦ pt.negative R.regular β _ lift nc)
  have all : PositivePrimes R.regular := by
    rcases t.alternative (R.regular.serreTheory can rep) with pos | ⟨i, sq, neg⟩
    · exact pos
    have nc : ¬ IsClosed {R.σ (i : R.Y)} :=
      fun cl ↦ neg.not_ge (minimal_rows amp min can rep i cl)
    have lo := pt.genus R.regular β nt v square nc
    have adj := (R.regular.serreTheory can rep).adjunction i
    omega
  have n (i : CodimensionOnePoint R.Y) : ¬ IsClosed {R.σ (i : R.Y)} :=
    fun cl ↦ (all i).not_ge (exceptional_neg R.regular amp cl).le
  exact ⟨⟨H, t⟩, all, fun i ↦ pt.genus R.regular β nt v square (n i),
    fun i ↦ pt.negative R.regular β _ lift (n i)⟩

theorem PositiveEnd.no_boundary (pt : PositiveEnd A) (nt : ¬ TrivialAlbanese k A.X)
    (v : Spec (.of F) ⟶ Spec (.of k))
    (comm : u ≫ (A.X ↘ Spec (.of k)) = (Y ↘ Spec (.of F)) ≫ v)
    (amp : ∃ a : LineBundleClass Y, a.IsAmple) (min : R.Minimal)
    {Ω : InvertibleSheaf R.Y} (can : IsCanonical F R.Y Ω) {K D : SchemeWeilDivisor R.Y}
    (rep : R.regular.line K = mk Ω) (eff : ∀ i, 0 ≤ D i)
    (lift : R.regular.line (K + D) = pullback R.σ (pullback u (A.regular.line A.K))) :
    D = 0 := by
  obtain ⟨-, sq, gen, neg⟩ := pt.after nt v comm amp min can rep eff lift
  by_contra ne
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ne
  have pos := (eff i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm
  have lo := row_lower R.regular eff i
  have ge := le_mul_of_one_le_left (sq i).le (show 1 ≤ D i from pos)
  have adj := (R.regular.serreTheory can rep).adjunction i
  have n := neg i
  rw [map_add] at n
  have := gen i
  omega

end Surfaces.Eff
