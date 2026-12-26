/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.StrictChain
import all Surfaces.Geonormal.RulingGeometry

/-! # Prime curves of the long fibre in Proposition 7.5 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}

/-- Number the total transforms from zero. Root zero is v, root one is C,
and the remaining roots form the tail. The survivor is the last transform. -/
structure LongFibre (R : RuledModel A.regular) (n : ℕ) where
  long : 3 ≤ n
  odd : n % 2 = 1
  L : Fin (n + 1) → SchemeWeilDivisor A.X
  u : SchemeWeilDivisor A.X
  original : RationalPrime A u
  adjacent : ∀ i : Fin n, RationalPrime A (L i.castSucc - L i.succ)
  survivor : RationalPrime A (L (Fin.last n))
  sectionPair : A.regular.pairing R.A u = 1
  vertical : ∀ i, A.regular.pairing R.A (L i) = 0
  orth : A.regular.pairing u R.H = 0
  ones : ∀ i, A.regular.pairing (L i) R.H = 1
  square : A.regular.pairing u u = -2
  first : ∀ i, A.regular.pairing u (L i) = if i.val < 2 then 1 else 0
  diag : ∀ i j, A.regular.pairing (L i) (L j) = if i = j then -1 else 0
  fibre : fiberDegree R.ruling.g u = 0
  degree : ∀ i, fiberDegree R.ruling.g (L i) = 0

variable {f : FibreCycles A.X}

theorem singleOrder (g : TowerInputs t R S P) (blocks : t.Grouped R R.fibres)
    (single : R.fibres = [f]) : t.transforms = f.transforms := by
  classical
  have perm := g.grouped
  simp only [RuledModel.centres, single, List.flatMap_singleton] at perm
  obtain ⟨u, eq, spec⟩ := blocks
  have mem : f ∈ R.fibres := by simp [single]
  rw [eq] at mem
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
  have sub : (u b).transforms.Sublist t.transforms := by
    rw [(spec b).1]
    exact List.filter_sublist
  exact (sub.eq_of_length perm.length_eq).symm

variable [IsAlgClosed k]

theorem longFibreOfTower (g : TowerInputs t R S P) (span : SectionFibreSpan B S P)
    (blocks : t.Grouped R R.fibres) (two : R.data.a = 2) (single : R.fibres = [f])
    (ones : ∀ L ∈ f.transforms, A.regular.pairing L R.H = 1)
    (length : f.transforms.length = n + 1) (long : 3 ≤ n) (odd : n % 2 = 1) :
    Nonempty (LongFibre R n) := by
  have order := singleOrder g blocks single
  have size : t.transforms.length = n + 1 := order.symm ▸ length
  let L : Fin (n + 1) → SchemeWeilDivisor A.X :=
    fun i ↦ t.transforms[i.val]'(by omega)
  have mem (i) : L i ∈ t.transforms := List.getElem_mem _
  have one (D) (h : D ∈ t.transforms) := ones D (order ▸ h)
  have inj : Function.Injective L := by
    intro i j e
    exact Fin.ext (congrArg (@Fin.val t.transforms.length)
      (List.nodup_iff_injective_get.mp t.distinct
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) e))
  have diag (i j) : A.regular.pairing (L i) (L j) = if i = j then -1 else 0 := by
    split
    · next h => subst j; exact t.squares _ (mem i)
    · next h => exact t.disjoint _ (mem i) _ (mem j) (inj.ne h)
  have hf : f ∈ R.fibres := by simp [single]
  have fib := g.cycles f hf
  have inc := g.incidence f hf
  have eff : 0 ≤ f.cycle := inc.effective
  have orth := cycleOrth g.toBaseInputs fib
  have sec (i) : A.regular.pairing R.A (L i) = 0 := by
    rw [pairing_comm, g.sectionPull]
    exact t.vertical S _ (mem i)
  have vert (i) : fiberDegree R.ruling.g (L i) = 0 := by
    rw [← R.fibrePair fib, pairing_comm, orth _ (mem i)]
  have pair (D) : A.regular.pairing f.cycle D = A.regular.pairing R.F D := by
    rw [R.fibrePair fib, R.fibrePair g.fibre]
  have a : A.regular.pairing f.cycle R.H = 2 := by
    rw [pair]
    change (A.regular.pairing R.F R.H).toNat = 2 at two
    omega
  obtain ⟨j, hj⟩ := primeDown g.toBaseInputs span fib eff
  have base : RationalPrime B (t.down f.cycle) := by
    have eq := totalDown (cycleOrth g.toBaseInputs fib)
    have sq : B.regular.entry j j = 0 := by
      have h : B.regular.pairing (t.down f.cycle) (t.down f.cycle) = 0 := by
        rw [← t.totalPair, eq, pair, pairing_comm, pair, R.fibrePair g.fibre, g.fibreVertical]
      rwa [hj, pairing_single, one_mul, one_mul] at h
    have can : row B.regular j B.K = -2 := by
      rw [row, ← hj, ← t.canonicalPair, eq, ← g.canonical, R.fibrePair fib]
      exact R.ruling.degree (by rw [g.canonical]; exact A.serre)
    have adj := B.serre.adjunction j
    rw [weightOne, can, sq] at adj
    exact ⟨_, hj, by omega⟩
  let l : Fin (n + 1) := ⟨1, by omega⟩
  let U := f.cycle - (L 0 + L l)
  have init : (t.transforms.take 2).sum = L 0 + L l := by
    dsimp [L, l]
    obtain ⟨x, y, xs, eq, -⟩ := inc.initial
    simp [order, eq]
  have pos : 0 ≤ f.cycle - (t.transforms.take 2).sum := by
    obtain ⟨x, y, xs, eq, le⟩ := inc.initial
    simpa [order, eq] using sub_nonneg.mpr le
  have orig := originalPrime g.nef one orth a base pos
  rw [init] at orig
  have first (i) : A.regular.pairing U (L i) = if i.val < 2 then 1 else 0 := by
    rw [show U = f.cycle - _ from rfl, map_sub, LinearMap.sub_apply, map_add,
      LinearMap.add_apply, pairing_comm, orth _ (mem i), diag, diag]
    simp only [Fin.ext_iff, Fin.val_zero, l]
    split_ifs <;> omega
  refine ⟨⟨long, odd, L, U, orig, ?_, ?_, ?_, sec, ?_, fun i ↦ one _ (mem i), ?_,
    first, diag, ?_, vert⟩⟩
  · intro i
    have chain := inc.adjacent
    rw [← order] at chain
    exact (chainPrime g.nef one).getElem i.val (by omega) (chain.getElem i.val (by omega))
  · apply lastPrime (t := t)
    rw [List.getLast?_eq_getElem?]
    simp [L, size]
  · unfold U
    rw [map_sub, map_add, sec, sec, pairing_comm, R.fibrePair fib, g.sectionDegree]
    decide
  · unfold U
    rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, a, one _ (mem _),
      one _ (mem _)]
    decide
  · have z : A.regular.pairing U f.cycle = 0 := by
      unfold U
      rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, orth _ (mem _),
        orth _ (mem _), pair, pairing_comm, pair, R.fibrePair g.fibre, g.fibreVertical]
      decide
    conv_lhs => arg 2; unfold U
    rw [map_sub, map_add, z, first, first]
    simp [l]
  · rw [← R.fibrePair fib, pairing_comm]
    unfold U
    rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, orth _ (mem _),
      orth _ (mem _), pair, pairing_comm, pair, R.fibrePair g.fibre, g.fibreVertical]
    decide

end Surfaces.Geonormal.PointSequence
