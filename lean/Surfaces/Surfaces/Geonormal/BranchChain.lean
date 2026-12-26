/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.LongFibre

/-! # The alternating branch divisor of Proposition 7.5 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff Matrix
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}

namespace LongFibre

variable (c : LongFibre R n)

/-- The exceptional tail starts with v and C. -/
@[expose] def root (i : Fin n) := c.L i.castSucc - c.L i.succ

def central : Fin n := ⟨1, by have := c.long; omega⟩

theorem rootPair (i j : Fin n) :
    A.regular.pairing (c.root i) (c.root j) =
      if i = j then -2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := by
  simp only [root, map_sub, LinearMap.sub_apply, c.diag, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ]
  split_ifs <;> omega

theorem uPair (i : Fin n) :
    A.regular.pairing c.u (c.root i) = if i = c.central then 1 else 0 := by
  simp only [root, map_sub, c.first, Fin.val_castSucc, Fin.val_succ, central, Fin.ext_iff]
  split_ifs <;> omega

theorem sectionRoot (i : Fin n) : A.regular.pairing R.A (c.root i) = 0 := by
  rw [root, map_sub, c.vertical, c.vertical, sub_self]

theorem survivorPair (i : Fin n) :
    A.regular.pairing (c.root i) (c.L (Fin.last n)) = if i.val + 1 = n then 1 else 0 := by
  simp only [root, map_sub, LinearMap.sub_apply, c.diag, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ, Fin.val_last]
  split_ifs <;> omega

theorem rootOrth (i : Fin n) : A.regular.pairing (c.root i) R.H = 0 := by
  rw [root, map_sub, LinearMap.sub_apply, c.ones, c.ones, sub_self]

theorem rootVertical (i : Fin n) : fiberDegree R.ruling.g (c.root i) = 0 := by
  rw [root, map_sub, c.degree, c.degree, sub_self]

theorem different (i : Fin n) : c.u ≠ c.root i := by
  intro h
  exact zero_ne_one ((c.sectionRoot i).symm.trans (h ▸ c.sectionPair :
    A.regular.pairing R.A (c.root i) = 1))

theorem rootInjective : Function.Injective c.root := by
  intro i j eq
  by_contra ne
  have h := c.rootPair i j
  rw [eq, c.rootPair, ite_eq_right ne] at h
  split_ifs at h <;> omega

/-- In the chosen indexing the branch components have even indices. -/
def alternating (n : ℕ) := Finset.univ.filter (fun i : Fin n ↦ i.val % 2 = 0)

theorem mem_alternating (i : Fin n) : i ∈ alternating n ↔ i.val % 2 = 0 := by
  simp [alternating]

def branch := ∑ i ∈ alternating n, c.root i

theorem disjoint (i) (hi : i ∈ alternating n) (j) (hj : j ∈ alternating n) (ne : i ≠ j) :
    A.regular.pairing (c.root i) (c.root j) = 0 := by
  rw [mem_alternating] at hi hj
  rw [c.rootPair, ite_eq_right ne]
  split <;> omega

theorem avoidsSection : A.regular.pairing R.A c.branch = 0 := by
  simp [branch, map_sum, c.sectionRoot]

theorem avoidsOriginal : A.regular.pairing c.u c.branch = 0 := by
  rw [branch, map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have ne : i ≠ c.central := by
    rintro rfl
    simp [mem_alternating, central] at hi
  rw [c.uPair, ite_eq_right ne]

/-- Each unbranched tail component meets exactly two branch components. -/
theorem branchPair (i : Fin n) :
    A.regular.pairing (c.root i) c.branch = if i.val % 2 = 0 then -2 else 2 := by
  rw [branch, map_sum]
  split
  · next h =>
    rw [Finset.sum_eq_single_of_mem i ((mem_alternating i).mpr h)]
    · simp [c.rootPair]
    · intro j hj ne
      exact c.disjoint i ((mem_alternating i).mpr h) j hj ne.symm
  · next h =>
    have odd := c.odd
    let l : Fin n := ⟨i.val - 1, by omega⟩
    let r : Fin n := ⟨i.val + 1, by omega⟩
    have hl : l ∈ alternating n := (mem_alternating _).mpr (by dsimp [l]; omega)
    have hr : r ∈ alternating n := (mem_alternating _).mpr (by dsimp [r]; omega)
    have ne : r ≠ l := by simp only [l, r, Ne, Fin.ext_iff]; omega
    rw [← Finset.add_sum_erase _ _ hl,
      Finset.sum_eq_single_of_mem r (Finset.mem_erase.mpr ⟨ne, hr⟩)]
    · have ll : l.val = i.val - 1 := rfl
      have rr : r.val = i.val + 1 := rfl
      simp only [c.rootPair, Fin.ext_iff, ll, rr, true_or, ite_true]
      split_ifs <;> omega
    · intro j hj hn
      have jl := (Finset.mem_erase.mp hj).1
      have je := (mem_alternating _).mp (Finset.mem_erase.mp hj).2
      simp only [Ne, l, r, Fin.ext_iff] at jl hn
      rw [c.rootPair]
      split_ifs <;> omega

end LongFibre
end Surfaces.Geonormal.PointSequence
