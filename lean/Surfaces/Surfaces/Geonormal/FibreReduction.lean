/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.NormalCrossings

/-! # Recovering the initial fibre in Proposition 7.5

On the ruled model downstairs the section and fibre generate numerical divisor
classes. The section therefore has positive intersection with every vertical prime.
Its intersection one with the entire fibre forces a single reduced component.
-/

public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k}
  {t : PointSequence A B} {D : SchemeWeilDivisor A.X}
  {R : RuledModel A.regular} {S P : SchemeWeilDivisor B.X}

/-- A divisor orthogonal to the exceptional lattice is recovered from its pushforward. -/
theorem totalDown (orth : ∀ L ∈ t.transforms, A.regular.pairing L D = 0) :
    t.total (t.down D) = D := by
  induction t with
  | base => rfl
  | @step X Y Z s one u ih =>
    rw [transforms] at orth
    have eq : Transform.pull s (s.data.push D) = D := by
      rw [Transform.decompose s one, row, orth _ (by simp), zero_smul, add_zero]
    have prev (L) (hl : L ∈ u.transforms) :
        Y.regular.pairing L (s.data.push D) = 0 := by
      rw [← Transform.pair s, eq]
      exact orth _ (List.mem_append_left _ (List.mem_map_of_mem hl))
    rw [total, down, ih prev, eq]

private theorem effectiveDown (t : PointSequence A B) (pos : 0 ≤ D) : 0 ≤ t.down D := by
  induction t with
  | base => exact pos
  | step s _ u ih =>
    rw [down]
    exact ih (fun i ↦ pos (s.data.strict i))

private theorem effectiveTotal (t : PointSequence A B) (E : SchemeWeilDivisor B.X)
    (pos : 0 ≤ E) : 0 ≤ t.total E := by
  induction t with
  | base => exact pos
  | step s _ u ih =>
    rw [total]
    exact Transform.effective s (ih E pos)

/-- Numerical generation on the Hirzebruch surface, tested on prime curves. -/
@[expose] def SectionFibreSpan (B : Model k) (S P : SchemeWeilDivisor B.X) : Prop :=
  ∀ i, ∃ x y : ℤ, ∀ E, row B.regular i E = B.regular.pairing (x • S + y • P) E

private theorem verticalPositive (span : SectionFibreSpan B S P)
    (sq : B.regular.pairing P P = 0) (sec : B.regular.pairing S P = 1)
    {H : SchemeWeilDivisor B.X} (pos : B.regular.pairing P H > 0)
    (nef : ∀ i, 0 ≤ row B.regular i H) (i) (flat : row B.regular i P = 0) :
    0 < row B.regular i S := by
  obtain ⟨x, y, eq⟩ := span i
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at eq
  have ex := eq P
  rw [flat, sec, sq, mul_zero, mul_one, add_zero] at ex
  subst x
  simp only [zero_mul, zero_add] at eq
  rw [eq, pairing_comm, sec, mul_one]
  have h := nef i
  rw [eq] at h
  have lo := nonneg_of_mul_nonneg_left h pos
  obtain ⟨L, _, _, ample⟩ := B.regular.positive_section
  have a := ample i
  rw [eq] at a
  exact lo.lt_of_ne (by intro e; rw [← e, zero_mul] at a; exact lt_irrefl _ a)

private theorem singleOfDegree {E : SchemeWeilDivisor B.X} (eff : 0 ≤ E)
    (degree : B.regular.pairing E S = 1)
    (positive : ∀ i ∈ E.support, 0 < row B.regular i S) :
    ∃ i, E = Finsupp.single i 1 := by
  classical
  rw [expand_left] at degree
  have pos (i) (hi : i ∈ E.support) : 0 < E i * row B.regular i S :=
    mul_pos (lt_of_le_of_ne (eff i) (Finsupp.mem_support_iff.mp hi).symm) (positive i hi)
  obtain ⟨i, hi⟩ := Finset.nonempty_of_sum_ne_zero (degree.trans_ne one_ne_zero)
  rw [← Finset.add_sum_erase _ _ hi] at degree
  have rest : E.support.erase i = ∅ := by
    by_contra h
    have := Finset.sum_pos (s := E.support.erase i)
      (fun j hj ↦ pos j (Finset.mem_of_mem_erase hj)) (Finset.ne_empty_iff_nonempty.mp h)
    have := pos i hi
    omega
  rw [rest, Finset.sum_empty, add_zero] at degree
  have unit : E i = 1 := by
    have lo : 0 < E i := lt_of_le_of_ne (eff i) (Finsupp.mem_support_iff.mp hi).symm
    have hi' := mul_le_mul_of_nonneg_left (show 1 ≤ row B.regular i S from positive i hi) lo.le
    omega
  refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
  by_cases h : j = i
  · simp [h, unit]
  rw [Finsupp.single_eq_of_ne h]
  apply Finsupp.notMem_support_iff.mp
  intro hj
  have := Finset.mem_erase.mpr ⟨h, hj⟩
  simp [rest] at this

variable (g : BaseInputs t R S P)

include g

private theorem recover (fib : R.IsFibre D) : t.total (t.down D) = D := by
  apply totalDown
  intro L hl
  rw [pairing_comm, R.fibrePair fib, ← R.fibrePair g.fibre, pairing_comm, g.fibrePull]
  exact t.vertical _ _ hl

private theorem fibreNumerical (fib : R.IsFibre D) (E : SchemeWeilDivisor B.X) :
    B.regular.pairing (t.down D) E = B.regular.pairing P E := by
  rw [← t.projection, ← t.totalPair P E, ← g.fibrePull, R.fibrePair fib, R.fibrePair g.fibre]

/-- The pushforward of each effective degree-one fibre is a single reduced prime
on the model generated numerically by the section and the fibre. -/
theorem primeDown (span : SectionFibreSpan B S P) (fib : R.IsFibre D) (eff : 0 ≤ D) :
    ∃ i, t.down D = Finsupp.single i 1 := by
  have pos : 0 ≤ t.down D := effectiveDown t eff
  have sec : B.regular.pairing P S = 1 := by
    rw [← t.totalPair, ← g.fibrePull, ← g.sectionPull, R.fibrePair g.fibre, g.sectionDegree]
  have sq : B.regular.pairing P P = 0 := by
    rw [← t.totalPair, ← g.fibrePull, R.fibrePair g.fibre, g.fibreVertical]
  have horizontal : 0 < B.regular.pairing P (t.down R.H) := by
    rw [pairing_comm, ← t.projection, ← g.fibrePull, pairing_comm]
    exact g.horizontal
  have effPrime (i : CodimensionOnePoint B.X) :
      0 ≤ t.total (Finsupp.single i 1) := by
    classical
    apply effectiveTotal
    intro j
    change 0 ≤ Finsupp.single i (1 : ℤ) j
    simp only [Finsupp.single_apply]
    split <;> decide
  have nef (i) : 0 ≤ row B.regular i (t.down R.H) := by
    rw [row, pairing_comm, ← t.projection, pairing_comm]
    exact pair_nonneg A.regular (effPrime i) g.nef
  have baseNef (i) : 0 ≤ row B.regular i P := by
    rw [row, ← t.totalPair, ← g.fibrePull, pairing_comm, R.fibrePair g.fibre]
    exact fiberDegree_nonneg R.ruling.g (effPrime i)
  apply singleOfDegree pos ((fibreNumerical g fib S).trans sec)
  intro i hi
  apply verticalPositive span sq ((B.regular.pairing_comm _ _).trans sec) horizontal nef
  have z := (fibreNumerical g fib P).trans sq
  rw [expand_left] at z
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (show 0 ≤ t.down D j from pos j) (baseNef j))).mp z i hi)).resolve_left
      (Finsupp.mem_support_iff.mp hi)

variable [IsAlgClosed k]

/-- The two intersections needed for adjunction descend from the ruling.
No genus or transversality hypothesis is needed. -/
theorem crossingsOfFibre (fib : R.IsFibre D) {i}
    (prime : t.down D = Finsupp.single i 1) : t.SimpleFibre D ∧ Configuration A D := by
  have sq : B.regular.pairing (t.down D) (t.down D) = 0 := by
    rw [fibreNumerical g fib, pairing_comm, fibreNumerical g fib,
      ← t.totalPair, ← g.fibrePull, R.fibrePair g.fibre, g.fibreVertical]
  have can : B.regular.pairing (t.down D) B.K = -2 := by
    rw [← t.canonicalPair, recover g fib, ← g.canonical, R.fibrePair fib]
    exact R.ruling.degree (by rw [g.canonical]; exact A.serre)
  rw [prime, pairing_single, one_mul, one_mul] at sq
  rw [prime] at can
  have adj := B.serre.adjunction i
  rw [weightOne, sq, row, can] at adj
  exact crossingsOfPrime i prime (by omega)

theorem normalCrossings (span : SectionFibreSpan B S P) (fib : R.IsFibre D) (eff : 0 ≤ D) :
    t.SimpleFibre D ∧ Configuration A D := by
  obtain ⟨i, h⟩ := primeDown g span fib eff
  exact crossingsOfFibre g fib h

/-- On the final model the remaining local input concerns the curves contracted by μ. -/
@[expose] def ContractedComponents (t : PointSequence A B) (R : RuledModel A.regular) : Prop :=
  ∀ b : R.ruling.B, IsClosed {b} → ∀ D : SchemeWeilDivisor A.X,
    R.IsFibre D → 0 ≤ D → (∀ i : CodimensionOnePoint A.X, i ∈ D.support ↔ R.ruling.g i = b) →
    t.above D ≠ [] → ∃ G : CodimensionOnePoint A.X, ∀ i ∈ D.support, i ≠ G →
      row A.regular i R.H = 0 ∧ 0 ≤ row A.regular i A.K

theorem localFibres (span : SectionFibreSpan B S P) (contracted : ContractedComponents t R) :
    LocalFibres t R := by
  intro b cl E fib eff supp ne
  exact ⟨(normalCrossings g span fib eff).1, contracted b cl E fib eff supp ne⟩

/-- Proposition 7.5 from the section and fibre generators without crossing assumptions. -/
theorem excludedOfSpan (span : SectionFibreSpan B S P) (contracted : ContractedComponents t R)
    (rank : R.RankOne) (cases : Alternatives R.data) {n : ℕ}
    (lattice : (assembled g (localFibres g span contracted)).Lattice n)
    (cover : (assembled g (localFibres g span contracted)).CoverGeometry) : False :=
  excludedOfLocal g (localFibres g span contracted) rank cases lattice cover

end Surfaces.Geonormal.PointSequence
