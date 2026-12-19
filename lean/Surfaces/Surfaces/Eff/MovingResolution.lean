/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ResolvedChange
public import Surfaces.Red.Models.Contractions.Transport

/-! # Moving a boundary on the resolution

Take two members downstairs. The difference of their strict transforms
has a unique principal lift. Negativity makes the translated boundary
effective even at exceptional primes. Removing common components then
gives a nonzero nef divisor upstairs.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification

variable {k : Type u} [Field k] {S Y : Scheme.{u}} [S.Over (Spec (.of k))]
  (h : RegularSurface k S) {μ : S ⟶ Y} [IsModification μ] [IsNoetherian Y]
  {D K C E P : SchemeWeilDivisor S} {p : ℕ} {L : LineBundleClass S}
  (amp : ∃ a : LineBundleClass Y, a.IsAmple)

include amp in
theorem effective_of_exceptional_rows
    (strict : ∀ i : CodimensionOnePoint S, ¬ IsClosed {μ (i : S)} → 0 ≤ D i)
    (low : ∀ i : CodimensionOnePoint S, IsClosed {μ (i : S)} → row h i D ≤ 0) :
    ∀ i, 0 ≤ D i := by
  classical
  let exc : CodimensionOnePoint S → Prop := fun j ↦ IsClosed {μ (j : S)}
  let V := D.filter exc
  let U := D.filter (fun j ↦ ¬ exc j)
  have split : V + U = D := Finsupp.filter_add_filter_not D exc
  have eff (i) : 0 ≤ U i := by
    by_cases hi : exc i
    · simp [U, hi]
    simpa [U, hi] using strict i hi
  have supp : Exceptional.Supported μ V := by
    intro i hi
    rw [show V = D.filter exc from rfl, Finsupp.support_filter, Finset.mem_filter] at hi
    exact hi.2
  have pos : ∀ i, 0 ≤ V i := by
    apply exceptional_effective h amp supp
    intro i hi
    have a : exc i := supp i hi
    have b := away_nonneg h eff (i := i) (by simp [U, a])
    have c := low i a
    rw [← split, map_add] at c
    omega
  intro i
  rw [← split, Finsupp.add_apply]
  exact add_nonneg (pos i) (eff i)

theorem principal_negative_nef (t : h.line P = 1) (i) : 0 ≤ row h i P⁻ := by
  have pm (j) : P⁺ j = max (P j) 0 := by rw [posPart_def, Finsupp.sup_apply]; rfl
  have nm (j) : P⁻ j = max (-P j) 0 := by
    rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply]; rfl
  by_cases hi : 0 ≤ P i
  · exact away_nonneg h (Finsupp.le_def.mp (negPart_nonneg P)) (by rw [nm]; omega)
  have z := (numTrivial_rows h).mp
    (show NumTrivial k S (h.line P) by rw [t]; exact numTrivial_one) i
  rw [← posPart_sub_negPart P, map_sub] at z
  rw [← sub_eq_zero.mp z]
  exact away_nonneg h (Finsupp.le_def.mp (posPart_nonneg P)) (by rw [pm]; omega)

theorem negative_le (eff : ∀ i, 0 ≤ D i) (alt : ∀ i, 0 ≤ (D + p • P) i) :
    p • P⁻ ≤ D := by
  apply Finsupp.le_def.mpr
  intro i
  have a := alt i
  rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at a
  rw [Finsupp.smul_apply, nsmul_eq_mul, negPart_def, Finsupp.sup_apply, Finsupp.neg_apply,
    Finsupp.zero_apply]
  rcases max_choice (-P i) 0 with e | e
  · rw [e, mul_neg]
    omega
  rw [e, mul_zero]
  exact eff i

namespace CanonicalCycle

variable {h} (c : CanonicalCycle h μ p K C E L)

omit [IsModification μ] [AlgebraicGeometry.IsNoetherian Y]

include c in
theorem full_effective (i) : 0 ≤ ((p - 1) • C + E) i := by
  rw [Finsupp.add_apply]
  exact add_nonneg (scaled_effective c.strict.effective _ i) (c.effective i)

include c in
theorem row_eq (i) : row h i K + row h i ((p - 1) • C + E) = 0 := by
  rw [← map_add]
  exact (numTrivial_rows h).mp (c.canonical.symm ▸ c.num) i

end CanonicalCycle

/-- A principal difference moves at least one component of the boundary. -/
theorem MovingBoundary.principal [IsIntegral Y] {R : SchemeWeilDivisor Y}
    (move : MovingBoundary R) :
    ∃ Q : Scheme.CartierDivisor Y, Q.toLineBundleClass = 1 ∧
      (∃ i, Q.toWeilDivisor i < 0) ∧ ∀ j, 0 ≤ R j + Q.toWeilDivisor j := by
  obtain ⟨M, F, rfl, hm, ne, hf, -⟩ := move
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ne
  obtain ⟨N, hn, away⟩ := hm.2 i
  obtain ⟨Q, q, line⟩ := move_cartier 0 hn 1
  have q' : Q.toWeilDivisor = N - M := by
    simpa only [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_zero, zero_add, one_smul]
      using q
  refine ⟨Q, ?_, ⟨i, ?_⟩, fun j ↦ ?_⟩
  · simpa using line
  · have low := Finsupp.le_def.mp hm.1 i
    have nz := Finsupp.mem_support_iff.mp hi
    rw [q', Finsupp.sub_apply, away]
    change 0 ≤ M i at low
    omega
  · have nn : 0 ≤ N j :=
      Finsupp.le_def.mp ((Canonical.orders Y).mem_completeLinearSystem.mp hn).1 j
    have nf : 0 ≤ F j := Finsupp.le_def.mp hf j
    rw [q', Finsupp.sub_apply, Finsupp.add_apply]
    omega

variable [IsIntegral Y] [IsNormalScheme Y] [IsIntegral S] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] {R : SchemeWeilDivisor Y}

include amp in
theorem move_on_resolution
    (c : CanonicalCycle h μ p K (strict μ R) E L) (move : MovingBoundary R) :
    ∃ P : SchemeWeilDivisor S, h.line P = 1 ∧ (∃ i, P i < 0) ∧
      (p - 1) • P⁻ ≤ (p - 1) • strict μ R + E := by
  have := h.proper
  have := h.regularScheme
  have := isNoetherian_of_finiteType (S ↘ Spec (.of k))
  obtain ⟨Q, line, ⟨j, neg⟩, pos⟩ := move.principal
  obtain ⟨U, miss, rep⟩ := exceptional_part μ h Q
  let P := strict μ Q.toWeilDivisor + U
  have coeff (a) : P (strictPrime μ a) = Q.toWeilDivisor a := by
    rw [show P = strict μ Q.toWeilDivisor + U from rfl, Finsupp.add_apply, strict_coeff, miss,
      add_zero]
  rw [line, pullback_one] at rep
  refine ⟨P, rep, ⟨strictPrime μ j, by rw [coeff]; exact neg⟩, negative_le c.full_effective ?_⟩
  apply effective_of_exceptional_rows h (μ := μ) amp
  · intro i hi
    obtain ⟨a, rfl⟩ : i ∈ Set.range (strictPrime μ) := by_contra (fun out ↦
      hi (closed_of_not_strict μ (Y ↘ Spec (.of k)) h.dimension i out))
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      strict_coeff, coeff, nsmul_eq_mul, nsmul_eq_mul, add_right_comm, ← mul_add]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pos a)) (c.effective _)
  intro i hi
  have flat := (numTrivial_rows h).mp
    (show NumTrivial k S (h.line P) by rw [show h.line P = 1 from rep]; exact numTrivial_one) i
  have low := c.min i hi
  have eq := c.row_eq i
  rw [map_add, map_nsmul, flat, smul_zero]
  omega

namespace ResolvedChange

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] {x : RegularSurface k X}
  {ω : InvertibleSheaf X} (m : ResolvedChange x p ω)

noncomputable abbrev model : Model m.b.F :=
  ⟨m.A.Y, inferInstance, m.A.regular, m.K, m.A.regular.serreTheory m.canonical m.rep⟩

theorem moving (bad : ¬ GeometricallyReduced (X ↘ Spec (.of k))) :
    let _ := m.A.regular.integral
    ∃ P : SchemeWeilDivisor m.A.Y, m.A.regular.line P = 1 ∧ (∃ i, P i < 0) ∧
      (p - 1) • P⁻ ≤ (p - 1) • strict m.A.σ m.D + m.E := by
  intro _
  exact move_on_resolution m.A.regular (m.b.ample x) m.cycle (m.formula.moving bad)

theorem correction (bad : ¬ GeometricallyReduced (X ↘ Spec (.of k))) :
    m.model.Correction p := by
  have := m.A.regular.integral
  obtain ⟨P, line, ⟨i, neg⟩, le⟩ := m.moving bad
  let Δ := (p - 1) • strict m.A.σ m.D + m.E
  refine ⟨P⁻, Δ - (p - 1) • P⁻, Finsupp.le_def.mp (negPart_nonneg P), ?_,
    principal_negative_nef m.A.regular line, Finsupp.le_def.mp (sub_nonneg.mpr le), ?_⟩
  · intro z
    have a := DFunLike.congr_fun z i
    rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply] at a
    omega
  · rw [add_sub_cancel]
    have eq := numTrivial_pair m.A.regular (A := m.K + Δ)
      (m.cycle.canonical.symm ▸ m.cycle.num)
    apply LinearMap.ext
    intro B
    have z := eq B
    rw [map_add, LinearMap.add_apply] at z
    change m.A.regular.pairing (-m.K) B = m.A.regular.pairing Δ B
    rw [map_neg, LinearMap.neg_apply]
    omega

theorem exclude_point (bad : ¬ GeometricallyReduced (X ↘ Spec (.of k))) (hp : 7 ≤ p)
    {Z : Model m.b.F} (run : m.model.Reaches Z) (pt : Z.Point) : False :=
  Model.exclude_point hp (Model.transport run (m.correction bad)) pt

end ResolvedChange

end Surfaces.Eff
