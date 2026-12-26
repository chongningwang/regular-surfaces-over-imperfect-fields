/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.FibreIndex

/-! # Product of the local indices over occupied fibres -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff Matrix
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}

namespace FibreChange

def append (a : FibreChange R n) (b : FibreChange R m) : FibreChange R (n + m) where
  E := Fin.append a.E b.E
  L := Fin.append a.L b.L
  M := reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.M 0 0 b.M)
  c := Fin.append a.c b.c
  orth := by
    intro i
    cases i using Fin.addCases
    · rw [Fin.append_left]; apply a.orth
    · rw [Fin.append_right]; apply b.orth
  expansion := by
    intro i D
    rw [Fin.sum_univ_add]
    cases i using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, reindex_apply, submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    · apply a.expansion
    · apply b.expansion

theorem append_det (a : FibreChange R n) (b : FibreChange R m) :
    (a.append b).M.det.natAbs = a.M.det.natAbs * b.M.det.natAbs := by
  dsimp only [append]
  rw [det_reindex_self, det_fromBlocks_zero₂₁, Int.natAbs_mul]

theorem append_list (a : FibreChange R n) (b : FibreChange R m) :
    List.ofFn (a.append b).L = List.ofFn a.L ++ List.ofFn b.L := by
  rw [List.ofFn_add]
  change List.ofFn (fun i ↦ Fin.append a.L b.L (Fin.castAdd m i)) ++
    List.ofFn (fun i ↦ Fin.append a.L b.L (Fin.natAdd n i)) = _
  simp

end FibreChange

/-- Assemble the local changes of basis without choosing a global ordering of points. -/
theorem blockIndex (p : R.Presentation) (fs : List (FibreCycles A.X))
    (mem : ∀ f ∈ fs, f ∈ R.fibres)
    (bound : ∀ f ∈ fs, f.cycle.support.card ≤ f.transforms.length + 1) :
    ∃ n, ∃ b : FibreChange R n, List.ofFn b.L = fs.flatMap FibreCycles.transforms ∧
      b.M.det.natAbs = (fs.map fun f ↦ (f.cycle f.G).toNat).prod := by
  induction fs with
  | nil =>
    refine ⟨0, ⟨Fin.elim0, Fin.elim0, 1, 0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩, ?_, ?_⟩ <;>
      simp
  | cons f fs ih =>
    obtain ⟨b, l, idx⟩ := fibreIndex p (mem f (by simp)) (bound f (by simp))
    obtain ⟨_, c, lc, ic⟩ := ih (fun x h ↦ mem x (by simp [h])) (fun x h ↦ bound x (by simp [h]))
    exact ⟨_, b.append c, by rw [FibreChange.append_list, l, List.ofFn_get, lc, List.flatMap_cons],
      by rw [FibreChange.append_det, idx, ic, List.map_cons, List.prod_cons]⟩

variable [IsAlgClosed k]

/-- The chronological block above a point accounts for every component but one. -/
theorem groupedBound (g : TowerInputs t R S P) (span : SectionFibreSpan B S P)
    (blocks : t.Grouped R R.fibres) :
    ∀ f ∈ R.fibres, f.cycle.support.card ≤ f.transforms.length + 1 := by
  classical
  obtain ⟨u, eq, spec⟩ := blocks
  intro f hf
  have fib := g.cycles f hf
  have eff : 0 ≤ f.cycle := (g.incidence f hf).effective
  rw [eq] at hf
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hf
  obtain ⟨trans, supp⟩ := spec b
  have same : (u b).transforms = t.above (u b).cycle := by
    rw [trans, above]
    apply List.filter_congr
    intro L h
    exact decide_eq_decide.mpr (over_iff g.toBaseInputs fib eff supp h).symm
  rw [same]
  exact componentBound g.toBaseInputs span fib eff

omit [IsAlgClosed k] in
private theorem twoComponents (g : BaseInputs t R S P)
    {D L : SchemeWeilDivisor A.X} (fib : R.IsFibre D) (hl : L ∈ t.transforms) (le : L ≤ D) :
    1 < D.support.card := by
  classical
  have sub : L.support ⊆ D.support := by
    intro i hi
    have a := (t.effectiveCanonical L hl).1 i
    have b := le i
    have n := Finsupp.mem_support_iff.mp hi
    exact Finsupp.mem_support_iff.mpr (by omega)
  have neg := t.squares L hl
  have ne : L ≠ 0 := by intro h; simp [h] at neg
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ne
  by_contra! small
  have eq := cycleOrth g fib _ hl
  rw [pairing_comm, expand_left, Finset.sum_eq_single i] at eq
  · have z := (mul_eq_zero.mp eq).resolve_left (Finsupp.mem_support_iff.mp (sub hi))
    rw [expand_left, Finset.sum_eq_single i] at neg
    · simp [z] at neg
    · intro j hj h
      exact (h (Finset.card_le_one.mp small j (sub hj) i (sub hi))).elim
    · exact fun h ↦ (h hi).elim
  · intro j hj h
    exact (h (Finset.card_le_one.mp small j hj i (sub hi))).elim
  · exact fun h ↦ (h (sub hi)).elim

/-- The occupied points in the grouping theorem are exactly the reducible
fibres, tested on the full effective cycle above each point. -/
theorem occupiedIffReducible (g : BaseInputs t R S P) (span : SectionFibreSpan B S P)
    {b : R.ruling.B} {D : SchemeWeilDivisor A.X} (fib : R.IsFibre D) (eff : 0 ≤ D)
    (supp : ∀ i : CodimensionOnePoint A.X, i ∈ D.support ↔ R.ruling.g i = b) :
    b ∈ t.transforms.map (point R) ↔ 1 < D.support.card := by
  constructor
  · intro h
    obtain ⟨L, hl, eq⟩ := List.mem_map.mp h
    exact twoComponents g fib hl ((over_iff g fib eff supp hl).mpr eq)
  · intro h
    have bound := componentBound g span fib eff
    have ne : t.above D ≠ [] := by intro e; rw [e, List.length_nil] at bound; omega
    obtain ⟨L, mem⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨hl, le⟩ := t.mem_above.mp mem
    exact List.mem_map.mpr ⟨L, hl, (over_iff g fib eff supp hl).mp le⟩

end Surfaces.Geonormal.PointSequence
