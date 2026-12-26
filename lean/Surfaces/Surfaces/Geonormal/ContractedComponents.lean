/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.FibreReduction
public import Surfaces.Red.Models.ExceptionalCurves.Blocks

/-! # The unique surviving component in Proposition 7.5 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A B : Model k}
  {t : PointSequence A B} {D : SchemeWeilDivisor A.X}
  {R : RuledModel A.regular} {S P : SchemeWeilDivisor B.X}

variable (g : BaseInputs t R S P) (span : SectionFibreSpan B S P)
include g span in
theorem componentBound (fib : R.IsFibre D) (eff : 0 ≤ D) :
    D.support.card ≤ (t.above D).length + 1 := by
  classical
  obtain ⟨_, i, cs, mem, _, len, _⟩ :=
    (t.traceOfSimple (normalCrossings g span fib eff).1 (cycleOrth g fib)).components
  have eq : D.support = (i :: cs).toFinset := by
    ext j
    rw [List.mem_toFinset, mem, Finsupp.mem_support_iff]
  rw [eq, ← len]
  exact List.toFinset_card_le _

variable {E : Finset (CodimensionOnePoint A.X)}
  (orth : ∀ i ∈ E, row A.regular i R.H = 0)

private def label (R : RuledModel A.regular) (i : CodimensionOnePoint A.X) : R.ruling.B :=
  R.ruling.g i

open scoped Classical in
include g span orth in
private theorem capacity {b : R.ruling.B} (fib : R.IsFibre D) (eff : 0 ≤ D)
    (supp : ∀ i : CodimensionOnePoint A.X, i ∈ D.support ↔ R.ruling.g i = b) :
    ∃ G ∈ D.support, G ∉ E ∧
      E.filter (fun i ↦ label R i = b) ⊆ D.support.erase G ∧
      (D.support.erase G).card ≤ (t.transforms.toFinset.filter (fun L ↦ point R L = b)).card := by
  have pos : 0 < A.regular.pairing D R.H := by
    rw [R.fibrePair fib, ← R.fibrePair g.fibre]
    exact g.horizontal
  have miss : ∃ G ∈ D.support, G ∉ E := by
    by_contra! h
    rw [expand_left, Finset.sum_eq_zero (fun i hi ↦ by rw [orth i (h i hi), mul_zero])] at pos
    exact lt_irrefl _ pos
  obtain ⟨G, hg, ng⟩ := miss
  refine ⟨G, hg, ng, ?_, ?_⟩
  · intro i hi
    obtain ⟨he, eq⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨fun e ↦ ng (e ▸ he), (supp i).mpr eq⟩
  · have eq : (t.above D).toFinset = t.transforms.toFinset.filter (fun L ↦ point R L = b) := by
      ext L
      simp only [List.mem_toFinset, mem_above, Finset.mem_filter]
      exact and_congr_right (fun hl ↦ over_iff g fib eff supp hl)
    have nd : (t.above D).Nodup := t.distinct.filter _
    rw [← eq, List.toFinset_card_of_nodup nd, Finset.card_erase_of_mem hg]
    have := componentBound g span fib eff
    omega

variable (vertical : ∀ i ∈ E, IsClosed {R.ruling.g (i : A.X)})
  (rankCount : E.card = t.transforms.length)

include g span orth vertical in
/-- Each vertical exceptional prime uses one of the centres over its fibre. -/
theorem exceptionalCountLe : E.card ≤ t.transforms.length := by
  classical
  let T := E.image (label R)
  let f := fun x ↦ (E.filter (fun i ↦ label R i = x)).card
  let h := fun x ↦ (t.transforms.toFinset.filter (fun L ↦ point R L = x)).card
  have le : ∀ x ∈ T, f x ≤ h x := by
    intro x hx
    have closed : IsClosed {x} := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact vertical i hi
    obtain ⟨F, hf, pos, support⟩ := closedCycle (R := R) closed
    obtain ⟨_, _, _, sub, bound⟩ := capacity g span orth hf pos support
    exact (Finset.card_le_card sub).trans bound
  have maps : Set.MapsTo (label R) E T := fun _ hi ↦ Finset.mem_image_of_mem _ hi
  rw [Finset.card_eq_sum_card_fiberwise maps]
  refine (Finset.sum_le_sum le).trans ?_
  unfold h
  rw [Finset.sum_card_fiberwise_eq_card_filter _ T (point R)]
  exact (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)

include g span orth vertical rankCount in
/-- Equality of the two rank counts forces saturation on every closed fibre. -/
theorem uniqueSurvivor {b : R.ruling.B} (cl : IsClosed {b}) (fib : R.IsFibre D)
    (eff : 0 ≤ D) (supp : ∀ i : CodimensionOnePoint A.X, i ∈ D.support ↔ R.ruling.g i = b) :
    ∃! G, G ∈ D.support ∧ G ∉ E := by
  classical
  let T := insert b (E.image (label R))
  let f := fun x ↦ (E.filter (fun i ↦ label R i = x)).card
  let h := fun x ↦ (t.transforms.toFinset.filter (fun L ↦ point R L = x)).card
  have le : ∀ x ∈ T, f x ≤ h x := by
    intro x hx
    have closed : IsClosed {x} := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact cl
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact vertical i hi
    obtain ⟨F, hf, pos, support⟩ := closedCycle (R := R) closed
    obtain ⟨_, _, _, sub, bound⟩ := capacity g span orth hf pos support
    exact (Finset.card_le_card sub).trans bound
  have total : ∑ x ∈ T, f x = ∑ x ∈ T, h x := by
    apply le_antisymm (Finset.sum_le_sum le)
    have maps : Set.MapsTo (label R) E T :=
      fun _ hi ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
    unfold f h
    rw [← Finset.card_eq_sum_card_fiberwise maps, rankCount,
      Finset.sum_card_fiberwise_eq_card_filter _ T (point R)]
    exact (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)
  have eq := (Finset.sum_eq_sum_iff_of_le le).mp total b (Finset.mem_insert_self _ _)
  obtain ⟨G, hg, ng, sub, bound⟩ := capacity g span orth fib eff supp
  have full := Finset.eq_of_subset_of_card_le sub (bound.trans_eq eq.symm)
  refine ⟨G, ⟨hg, ng⟩, ?_⟩
  rintro i ⟨hi, ni⟩
  by_contra ne
  exact ni (Finset.mem_filter.mp (full.symm ▸ Finset.mem_erase.mpr ⟨ne, hi⟩ :
    i ∈ E.filter (fun j ↦ label R j = b))).1

variable {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
  {μ : A.X ⟶ Z} [IsModification μ] {l : Type u} [Field l]
  (q : Z ⟶ Spec (.of l)) [LocallyOfFiniteType q]
  (cart : Exceptional.CartierMultiples Z) (minimal : A.NoExceptionalFirstKind μ)
  (exc : ∀ i ∈ E, IsClosed {μ (i : A.X)})

include q cart minimal in
/-- Minimality rules out self-intersection −1 on a contracted rational curve. -/
theorem canonicalNonneg (i : CodimensionOnePoint A.X) (hi : IsClosed {μ (i : A.X)})
    (zero : curveGenus k i = 0) : 0 ≤ row A.regular i A.K := by
  let v : Exceptional.Vertex μ := ⟨i, hi⟩
  have neg : A.regular.entry i i < 0 := Exceptional.self_negative A.regular v q cart
  have ne : A.regular.entry i i ≠ -weight k i := fun h ↦ minimal v ⟨zero, h⟩
  have adj := A.serre.adjunction i
  rw [weightOne, zero] at adj
  rw [weightOne] at ne
  omega

open TauCeti.AlgebraicGeometry.LineBundleClass

variable {M : LineBundleClass Z} (rep : A.regular.line R.H = pullback μ M)

include g span vertical rankCount q cart minimal exc rep

/-- Vertical exceptional primes account for all but one component on each closed fibre. -/
theorem contractedOfRank : ContractedComponents t R := by
  intro b cl F fib eff supp _
  have zero (i) (hi : i ∈ E) : row A.regular i R.H = 0 :=
    (Exceptional.contracted (σ := μ) ⟨i, exc i hi⟩).zero rep
  obtain ⟨G, _, unique⟩ := uniqueSurvivor g span zero vertical rankCount cl fib eff supp
  refine ⟨G, ?_⟩
  intro i hi ne
  have mem : i ∈ E := by
    by_contra h
    exact ne (unique i ⟨hi, h⟩)
  exact ⟨zero i mem, canonicalNonneg q cart minimal i (exc i mem)
    ((normalCrossings g span fib eff).2.genus i hi)⟩

/-- Proposition 7.5 with the component conditions deduced from the resolution. -/
theorem excludedOfRank (rank : R.RankOne) (cases : Alternatives R.data) {n : ℕ}
    (lattice : (assembled g (localFibres g span
      (contractedOfRank g span vertical rankCount q cart minimal exc rep))).Lattice n)
    (cover : (assembled g (localFibres g span
      (contractedOfRank g span vertical rankCount q cart minimal exc rep))).CoverGeometry) :
    False :=
  excludedOfSpan g span (contractedOfRank g span vertical rankCount q cart minimal exc rep)
    rank cases lattice cover

end Surfaces.Geonormal.PointSequence
