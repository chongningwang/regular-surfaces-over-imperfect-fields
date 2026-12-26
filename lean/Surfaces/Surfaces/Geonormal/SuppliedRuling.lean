/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.CoverExclusion
import all Surfaces.Geonormal.FibreIncidence
import all Surfaces.Geonormal.HirzebruchTower
import all Surfaces.Geonormal.RankCount
import all Surfaces.Geonormal.RulingGeometry

/-! # Proposition 7.5 for a supplied ruling in characteristic at least seven -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}

variable [IsAlgClosed k] {Z : Scheme.{u}} {μ : A.X ⟶ Z} [IsModification μ]

/-- Lemma 7.4 as a hypothesis on a ruling, with the section and general
fibre exhibited. Neither the exponent nor a contraction tower is required. -/
def RulingConclusion (μ : A.X ⟶ Z) [IsModification μ] (H : SchemeWeilDivisor A.X)
    (r : NegativeRuling k A.X A.K) (p : ℕ) : Prop :=
  ∃ (i : CodimensionOnePoint A.X) (F : SchemeWeilDivisor A.X),
    let R : RuledModel A.regular := ⟨A.K, r, H, primeDiv i, F, [], p, 0⟩
    R.IsFibre F ∧ horizontals μ R = {i} ∧ horizontalDegree (onPrime r.g i) = 1 ∧
      Alternatives R.data

variable [Z.Over (Spec (.of k))] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
  [IsProper (Z ↘ Spec (.of k))]

section
variable {s : ConductorData k Z R.p} [CharP k R.p] (d : Resolved s μ R.H)
  (seven : 7 ≤ R.p) (tower : SectionTower μ t R S P)
  {i : CodimensionOnePoint A.X} (single : horizontals μ R = {i})
  (one : horizontalDegree (onPrime R.ruling.g i) = 1)

omit [IsAlgClosed k] [CharP k R.p] in
include d seven tower single one in
theorem baseOfSection : BaseInputs t R S P := by
  obtain ⟨j, hj, eq⟩ := tower.chosen
  rw [single, Finset.mem_singleton] at hj
  subst j
  have cl := ((mem_horizontals i).mp (show i ∈ horizontals μ R by simp [single])).1
  have big := d.big (by omega)
  have nef := nefOfPullback d.rep s.ample
  refine ⟨tower.canonical, tower.sectionPull, tower.fibrePull, spanDivisors tower.span _,
    tower.adjunction, nef, big, ?_, fibrePositive tower.fibre tower.canonical nef big,
    ?_, ?_, tower.fibre, ?_, ?_⟩
  · rw [tower.canonical]
    exact d.anticanonical (by omega)
  · rw [← t.totalPair, ← tower.sectionPull, eq, primeDiv, pairing_single, one_mul, one_mul]
    exact Exceptional.self_negative A.regular (σ := μ) ⟨i, cl⟩ (Z ↘ Spec (.of k)) s.cart
  · rw [eq]
    exact (Exceptional.contracted (σ := μ) ⟨i, cl⟩).zero d.rep
  · rw [eq, fiberDegree_prime, one, Nat.cast_one]
  · rw [← R.fibrePair tower.fibre, fibreSquare tower.fibre]

include d seven tower single one in
theorem excludedOfSection (cases : Alternatives R.data) (h : LocalKernels μ R.p)
    (det : exceptionalDet μ = 2 * R.p ^ R.e) (cover : CoverTheory μ h.special R.p) :
    False := by
  let g := baseOfSection d seven tower single one
  obtain ⟨j, hj, eq⟩ := tower.chosen
  have cl := ((mem_horizontals j).mp hj).1
  have only (l : CodimensionOnePoint A.X) (closed : IsClosed {μ (l : A.X)})
      (hor : ¬ IsClosed {R.ruling.g (l : A.X)}) : R.A = primeDiv l := by
    have hl : l ∈ horizontals μ R := (mem_horizontals _).mpr ⟨closed, hor⟩
    rw [single, Finset.mem_singleton] at hj hl
    rw [hl, ← hj, eq]
  have count := rankEqualityOfPicardNumber d.over d.rep s.pic s.cart g tower.span only
  let loc := localFibres g tower.span
    (contractedOfPicardNumber d.over d.rep s.pic s.cart g tower.span only d.minimal)
  obtain ⟨inputs, groups⟩ := assembled_spec g loc
  have pos := positiveOffExceptional d.rep s.ample
  obtain ⟨L⟩ := latticeOfTower inputs tower.span groups pos count ⟨j, eq⟩ only det
  have double := coverOfLongChain inputs tower.span groups pos count ⟨⟨j, cl⟩, eq⟩
    (fun l hor ↦ only l.val l.property hor) h (show 2 < R.p by omega) cover
  exact excludedOfLocal g loc (rankOneOfSetup d seven tower.canonical tower.fibre) cases L double
end

variable {p : ℕ} [CharP k p] {s : ConductorData k Z p} {H : SchemeWeilDivisor A.X}
  (d : Resolved s μ H) (theory : ResolutionTheory k) (can : CanonicalModel A)
  (r : NegativeRuling k A.X A.K) (h : LocalKernels μ p) (cover : CoverTheory μ h.special p)

include d theory can h cover in
/-- First assertion of Proposition 7.5 under the local kernel and cover hypotheses. -/
theorem excludedOfSuppliedRuling (seven : 7 ≤ p) (gen : Scheme.genus k r.B = 0)
    (given : RulingConclusion μ H r p) : False := by
  obtain ⟨i, F, fib, single, one, cases⟩ := given
  let disc := h.discriminants (by omega)
  let R : RuledModel A.regular := ⟨A.K, r, H, primeDiv i, F, [], p, disc.total⟩
  have uniq : horizontals μ R = {i} := by
    ext l
    rw [mem_horizontals, ← single, mem_horizontals]
  have cl := ((mem_horizontals i).mp (show i ∈ horizontals μ R by simp [uniq])).1
  obtain ⟨B, t, q, a, j, P, -, -, -, tower⟩ :=
    towerOfRuling (H := H) (p := p) (e := disc.total) theory can
      (shortOfSetup (R := R) d (show 0 < p by omega)) gen one fib cl
  exact excludedOfSection d seven tower uniq one cases h disc.determinant cover

end Surfaces.Geonormal.PointSequence
