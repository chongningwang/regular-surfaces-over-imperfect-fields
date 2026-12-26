/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ExceptionalDeterminant
import all Surfaces.Geonormal.RulingGeometry

/-! # The exceptional lattice of the assembled ruling -/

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

variable {Z : Scheme.{u}} {μ : A.X ⟶ Z} [IsModification μ]

theorem multiplicityProductPos (h : R.Presentation) :
    0 < (R.data.fibres.map Fibre.m).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hw
  let a := (A.regular.pairing R.F R.H).toNat
  have ha : (a : ℤ) = A.regular.pairing R.F R.H := Int.toNat_of_nonneg h.horizontal.le
  have pos := h.horizontal
  have valid := (h.localData f hf).valid (a := a)
    (by rw [R.fibrePair (h.cycles f hf), ha, R.fibrePair h.fibre])
    ((R.fibrePair (h.cycles f hf) _).trans (R.ruling.degree h.duality)) (by omega) h.nef
  exact lt_of_lt_of_le (by decide : 0 < 2) valid.mult

namespace FibreChange
variable (b : FibreChange R n) (g : TowerInputs t R S P)
  (ls : List.ofFn b.L = R.centres) (nz : b.M.det ≠ 0)
  (positive : ∀ i : CodimensionOnePoint A.X, ¬ IsClosed {μ (i : A.X)} →
    0 < row A.regular i R.H)

include g ls positive in
theorem verticalMem (i) : b.E i ∈ verticalPrimes μ R := by
  refine (mem_verticalPrimes _).mpr ⟨?_, ?_⟩
  · by_contra out
    exact (positive _ out).ne' (b.orth i)
  · apply closed_of_fiberDegree_zero A.regular R.ruling.base R.ruling.ample _
      (b.vertical (presentation g) ls i)
    · simp [primeDiv]
    · intro j
      classical
      rw [primeDiv, Finsupp.single_apply]
      split <;> simp

include g ls nz positive in
theorem verticalRange (count : (verticalPrimes μ R).card = t.transforms.length) :
    Set.range b.E = ↑(verticalPrimes μ R) := by
  classical
  have inj : Function.Injective b.E := by
    intro i j eq
    have h : b.vectors i.succ.succ = b.vectors j.succ.succ := by simp [vectors, eq]
    exact Fin.succ_injective _ (Fin.succ_injective _ (b.injective (presentation g) ls nz h))
  have eq : Finset.univ.image b.E = verticalPrimes μ R := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr fun i _ ↦ b.verticalMem g ls positive i
    · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin, count,
        ← g.grouped.length_eq, ← ls, List.length_ofFn]
  rw [← eq, Finset.coe_image, Finset.coe_univ, Set.image_univ]

include g ls nz positive in
/-- The vertical curves exhaust the vertical exceptional primes by the rank count.
Prepending the chosen section gives all exceptional curves exactly once. -/
theorem exceptionalBasis (count : (verticalPrimes μ R).card = t.transforms.length)
    (chosen : ∃ i, R.A = primeDiv i)
    (only : ∀ i : CodimensionOnePoint A.X, IsClosed {μ (i : A.X)} →
      ¬ IsClosed {R.ruling.g (i : A.X)} → R.A = primeDiv i) :
    ∃ v : Fin (n + 1) ≃ Vertex μ, ∀ i, b.vectors i.succ = primeDiv (v i).val := by
  obtain ⟨l, hl⟩ := chosen
  have cl : IsClosed {μ (l : A.X)} := by
    by_contra out
    have z := g.orthogonal
    rw [hl] at z
    exact (positive l out).ne' z
  let v : Fin (n + 1) → Vertex μ := Fin.cons ⟨l, cl⟩
    (fun i ↦ ⟨b.E i, ((mem_verticalPrimes _).mp (b.verticalMem g ls positive i)).1⟩)
  have spec (i) : b.vectors i.succ = primeDiv (v i).val := by
    cases i using Fin.cases <;> simp [vectors, v, hl]
  have inj : Function.Injective v := by
    intro i j h
    apply Fin.succ_injective (n + 1)
    apply b.injective (presentation g) ls nz
    rw [spec, spec, h]
  have onto : Function.Surjective v := by
    intro i
    by_cases c : IsClosed {R.ruling.g (i.val : A.X)}
    · have mem : i.val ∈ Set.range b.E := by
        rw [b.verticalRange g ls nz positive count]
        exact (mem_verticalPrimes _).mpr ⟨i.property, c⟩
      obtain ⟨j, hj⟩ := mem
      exact ⟨j.succ, Subtype.ext (by simpa [v] using hj)⟩
    · have h := hl.symm.trans (only i.val i.property c)
      exact ⟨0, Subtype.ext (Finsupp.single_left_injective (by decide : (1 : ℤ) ≠ 0) h)⟩
  exact ⟨Equiv.ofBijective v ⟨inj, onto⟩, spec⟩

end FibreChange

variable [IsAlgClosed k]

/-- The lattice construction uses the determinant of the intrinsic exceptional
matrix, independent of the order chosen by the fibre decomposition. -/
theorem latticeOfTower (g : TowerInputs t R S P) (span : SectionFibreSpan B S P)
    (blocks : t.Grouped R R.fibres)
    (positive : ∀ i : CodimensionOnePoint A.X, ¬ IsClosed {μ (i : A.X)} →
      0 < row A.regular i R.H)
    (count : (verticalPrimes μ R).card = t.transforms.length)
    (chosen : ∃ i, R.A = primeDiv i)
    (only : ∀ i : CodimensionOnePoint A.X, IsClosed {μ (i : A.X)} →
      ¬ IsClosed {R.ruling.g (i : A.X)} → R.A = primeDiv i)
    (det : exceptionalDet μ = 2 * R.p ^ R.e) :
    Nonempty (R.Lattice (t.transforms.length + 1)) := by
  have p := presentation g
  obtain ⟨n, b, ls, idx⟩ := blockIndex p R.fibres (fun _ h ↦ h) (groupedBound g span blocks)
  change List.ofFn b.L = R.centres at ls
  have prod : b.M.det.natAbs = (R.data.fibres.map Fibre.m).prod := by
    rw [idx, RuledModel.data, List.map_map]
    rfl
  have nz : b.M.det ≠ 0 := by
    intro eq
    have pos := multiplicityProductPos p
    rw [← prod, eq, Int.natAbs_zero] at pos
    exact lt_irrefl _ pos
  obtain ⟨v, enum⟩ := b.exceptionalBasis g ls nz positive count chosen only
  have len : t.transforms.length = n := by
    rw [← g.grouped.length_eq, ← ls, List.length_ofFn]
  rw [len]
  refine ⟨⟨b.vectors, rfl, ?_, b.span p ls nz, b.U, b.changeᵀ, b.unimodular p ls,
    by rw [det_transpose, b.index, prod], by rw [transpose_transpose, b.gram], ?_⟩⟩
  · intro i ne
    cases i using Fin.cases with
    | zero => contradiction
    | succ i =>
      cases i using Fin.cases with
      | zero => exact g.orthogonal
      | succ i => exact b.orth i
  · simp_rw [enum]
    exact (exceptionalReindex v).trans det

end Surfaces.Geonormal.PointSequence
