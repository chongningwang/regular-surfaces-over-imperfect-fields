/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.BranchChain
import all Surfaces.Geonormal.ExceptionalDeterminant
import all Surfaces.Geonormal.BranchChain

/-! # The exceptional locus and the branch divisor over the special point -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff Matrix
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}

open Exceptional
variable {Z : Scheme.{u}} {μ : A.X ⟶ Z}

/-- Exceptional prime divisors as elements of the intersection lattice. -/
@[expose] def OverCentre (μ : A.X ⟶ Z) (D : SchemeWeilDivisor A.X) : Prop :=
  ∃ i : Vertex μ, D = primeDiv i.val

theorem OverCentre.meet {i j : Vertex μ}
    (nz : A.regular.pairing (primeDiv i.val) (primeDiv j.val) ≠ 0) :
    imagePoint μ i = imagePoint μ j := by
  by_contra ne
  exact nz ((row_prime _ _ _).trans (separateBlocks μ i j ne))

/-- The geometric conditions on the branch downstairs. -/
structure BranchLocus (μ : A.X ⟶ Z) (z : Z) (D : SchemeWeilDivisor A.X) : Prop where
  centre : ∀ i : Vertex μ, imagePoint μ i = z
  nonzero : ∃ i, D i = 1
  reduced : ∀ i, D i = 0 ∨ D i = 1
  curves : ∀ i ∈ D.support, IsClosed {μ (i : A.X)} ∧ curveGenus k i = 0
  separate : ∀ i ∈ D.support, ∀ j ∈ D.support, i ≠ j → A.regular.entry i j = 0
  even : ∀ i : Vertex μ, Even (row A.regular i.val D)

namespace LongFibre

variable (c : LongFibre R n) [IsModification μ]

/-- The section, original fibre and the n consecutive differences give a
complete list of the exceptional primes. -/
structure Exhausts (c : LongFibre R n) (μ : A.X ⟶ Z) : Prop where
  horizontal : OverCentre μ R.A
  original : OverCentre μ c.u
  tail : ∀ i, OverCentre μ (c.root i)
  full : ∀ D, OverCentre μ D → D = R.A ∨ D = c.u ∨ ∃ i, D = c.root i

theorem exhausts (positive : ∀ i : CodimensionOnePoint A.X, ¬ IsClosed {μ (i : A.X)} →
      0 < row A.regular i R.H)
    (count : (verticalPrimes μ R).card = n + 1)
    (chosen : OverCentre μ R.A)
    (only : ∀ i : Vertex μ, ¬ IsClosed {R.ruling.g (i.val : A.X)} → R.A = primeDiv i.val) :
    c.Exhausts μ := by
  classical
  let V : Option (Fin n) → SchemeWeilDivisor A.X
    | none => c.u
    | some i => c.root i
  have inj : Function.Injective V := by
    rintro (_ | i) (_ | j) eq
    · rfl
    · exact (c.different _ eq).elim
    · exact (c.different _ eq.symm).elim
    · exact congrArg some (c.rootInjective eq)
  have data (i) : RationalPrime A (V i) ∧ A.regular.pairing (V i) R.H = 0 ∧
      fiberDegree R.ruling.g (V i) = 0 := by
    cases i with
    | none => exact ⟨c.original, c.orth, c.fibre⟩
    | some i => exact ⟨c.adjacent i, c.rootOrth i, c.rootVertical i⟩
  have mem (i) : ∃ j ∈ verticalPrimes μ R, V i = primeDiv j := by
    obtain ⟨⟨j, eq, _⟩, z, d⟩ := data i
    rw [eq] at z d
    refine ⟨j, (mem_verticalPrimes _).mpr ⟨?_, ?_⟩, eq⟩
    · exact by_contra fun out ↦ (positive _ out).ne' z
    · apply closed_of_fiberDegree_zero A.regular R.ruling.base R.ruling.ample _ d
      · simp [primeDiv]
      · intro l
        rw [primeDiv, Finsupp.single_apply]
        split <;> simp
  choose e he eq using mem
  have ie : Function.Injective e := fun i j h ↦ inj (by rw [eq, eq j, h])
  have all : Finset.univ.image e = verticalPrimes μ R := by
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ ↦ he i)
    rw [Finset.card_image_of_injective _ ie, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, count]
  have cl (i) : OverCentre μ (V i) :=
    ⟨⟨_, ((mem_verticalPrimes _).mp (he i)).1⟩, eq i⟩
  refine ⟨chosen, cl none, fun i ↦ cl (some i), ?_⟩
  rintro D ⟨j, rfl⟩
  by_cases closed : IsClosed {R.ruling.g (j.val : A.X)}
  · have hj := (mem_verticalPrimes (μ := μ) (R := R) j.val).mpr ⟨j.property, closed⟩
    rw [← all] at hj
    obtain ⟨i, _, h⟩ := Finset.mem_image.mp hj
    rw [← h, ← eq]
    cases i with
    | none => exact .inr (.inl rfl)
    | some i => exact .inr (.inr ⟨i, rfl⟩)
  exact .inl (only j closed).symm

variable {c} (ex : c.Exhausts μ)

include ex in
omit [IsModification μ] in
theorem commonCentre (i j : Vertex μ) : imagePoint μ i = imagePoint μ j := by
  obtain ⟨a, ha⟩ := ex.horizontal
  obtain ⟨u, hu⟩ := ex.original
  choose r hr using ex.tail
  have along (l h : Fin n) (adj : l.val + 1 = h.val) :
      imagePoint μ (r l) = imagePoint μ (r h) := by
    apply OverCentre.meet
    rw [← hr, ← hr, c.rootPair]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  have same (l : Fin n) : imagePoint μ (r l) = imagePoint μ (r c.central) := by
    have mid : c.central.val = 1 := rfl
    induction l using WellFounded.induction (measure (fun l : Fin n ↦ l.val)).wf with
    | h l ih =>
      by_cases lo : l.val = 0
      · exact along _ _ (by omega)
      let d : Fin n := ⟨l.val - 1, by omega⟩
      have pred : d.val + 1 = l.val := Nat.sub_add_cancel (by omega)
      exact (along d l pred).symm.trans (ih d (show d.val < l.val by omega))
  have au : imagePoint μ a = imagePoint μ u := by
    apply OverCentre.meet
    rw [← ha, ← hu, c.sectionPair]
    decide
  have mid : imagePoint μ u = imagePoint μ (r c.central) := by
    apply OverCentre.meet
    rw [← hu, ← hr, c.uPair, ite_eq_left rfl]
    decide
  have inj {l h : Vertex μ} (eq : primeDiv l.val = primeDiv h.val) : l = h :=
    Subtype.ext (Finsupp.single_left_injective (by decide : (1 : ℤ) ≠ 0) eq)
  have all (l : Vertex μ) : imagePoint μ l = imagePoint μ (r c.central) := by
    rcases ex.full _ ⟨l, rfl⟩ with e | e | ⟨h, e⟩
    · rw [inj (e.trans ha), au, mid]
    · rw [inj (e.trans hu), mid]
    · rw [inj (e.trans (hr h)), same]
  exact (all i).trans (all j).symm

include ex in
theorem branchLocus {p : ℕ} (h : LocalKernels μ p) :
    BranchLocus μ h.special c.branch := by
  classical
  have spec (i : Fin n) : ∃ j : CodimensionOnePoint A.X, c.root i = primeDiv j ∧
      IsClosed {μ (j : A.X)} ∧ curveGenus k j = 0 := by
    obtain ⟨j, e, gen⟩ := c.adjacent i
    obtain ⟨l, eq⟩ := ex.tail i
    have jl : j = l.val := Finsupp.single_left_injective (by decide : (1 : ℤ) ≠ 0)
      (e.symm.trans eq)
    exact ⟨j, e, jl.symm ▸ l.property, gen⟩
  choose v hv closed genus using spec
  have iv : Function.Injective v := fun i j eq ↦ c.rootInjective (by rw [hv, hv j, eq])
  have definition : c.branch = ∑ i ∈ alternating n, primeDiv (v i) := by
    simp only [branch, hv]
  have one (i) (hi : i ∈ alternating n) : c.branch (v i) = 1 := by
    rw [definition, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i hi]
    · simp [primeDiv]
    · intro j _ ne
      exact Finsupp.single_eq_of_ne (iv.ne ne.symm)
  have zero (j) (miss : ¬ ∃ i ∈ alternating n, v i = j) : c.branch j = 0 := by
    rw [definition, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i hi ↦ Finsupp.single_eq_of_ne fun eq ↦ miss ⟨i, hi, eq.symm⟩
  have mem (j) (hj : j ∈ c.branch.support) : ∃ i ∈ alternating n, v i = j :=
    by_contra fun bad ↦ Finsupp.mem_support_iff.mp hj (zero j bad)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have occ := h.occupied
    rw [centresOfResolution] at occ
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp occ
    exact (commonCentre ex i j).trans eq
  · let i : Fin n := ⟨0, by have := c.long; omega⟩
    exact ⟨_, one i ((mem_alternating _).mpr rfl)⟩
  · intro j
    by_cases e : ∃ i ∈ alternating n, v i = j
    · obtain ⟨i, hi, rfl⟩ := e
      exact .inr (one i hi)
    exact .inl (zero j e)
  · intro j hj
    obtain ⟨i, _, rfl⟩ := mem j hj
    exact ⟨closed i, genus i⟩
  · intro l hl m hm ne
    obtain ⟨i, hi, rfl⟩ := mem l hl
    obtain ⟨j, hj, rfl⟩ := mem m hm
    have pair := c.disjoint i hi j hj (fun e ↦ ne (congrArg v e))
    rw [hv, hv] at pair
    exact (row_prime _ _ _).symm.trans pair
  · intro i
    change Even (A.regular.pairing (primeDiv i.val) c.branch)
    rcases ex.full _ ⟨i, rfl⟩ with e | e | ⟨j, e⟩
    · rw [e, c.avoidsSection]; exact ⟨0, by decide⟩
    · rw [e, c.avoidsOriginal]; exact ⟨0, by decide⟩
    rw [e, c.branchPair]
    split
    · exact ⟨-1, by decide⟩
    · exact ⟨1, by decide⟩

end LongFibre
end Surfaces.Geonormal.PointSequence
