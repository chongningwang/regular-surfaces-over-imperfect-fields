/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.LocalKernels

/-! # Strict transforms in the long fibre of Proposition 7.5 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}

open Transform

/-- A reduced prime with arithmetic genus zero. -/
@[expose] def RationalPrime (A : Model k) (D : SchemeWeilDivisor A.X) : Prop :=
  ∃ i, D = primeDiv i ∧ curveGenus k i = 0

variable {D H : SchemeWeilDivisor A.X} (s : Model.Step A B)

private theorem primeLift {i : CodimensionOnePoint B.X}
    (eq : s.data.push D = primeDiv i) :
    D = primeDiv (s.data.strict i) + D s.data.e • exceptional s := by
  classical
  apply Finsupp.ext
  intro j
  rcases s.data.cover j with rfl | ⟨l, rfl⟩
  · simp [primeDiv, Transform.exceptional, Ne.symm (s.data.separate i)]
  have h : D (s.data.strict l) = primeDiv i l := DFunLike.congr_fun eq l
  simp [h, primeDiv, Transform.exceptional, Finsupp.single_apply, s.data.separate l,
    s.data.strict.injective.eq_iff]

variable [IsAlgClosed k]

private theorem strictOfOne (w : weight k s.data.e = 1)
    (eff : 0 ≤ D) (hit : row A.regular s.data.e D = 1)
    (old : RationalPrime B (s.data.push D)) : RationalPrime A D := by
  obtain ⟨i, eq, genus⟩ := old
  obtain ⟨zero, bit⟩ := Configuration.strictGenus s w i genus
  have lift := primeLift s eq
  have c := congrArg (row A.regular s.data.e) lift
  rw [hit, map_add, row_prime, map_zsmul, smul_eq_mul] at c
  have sq : row A.regular s.data.e (exceptional s) = -1 := square s w
  rw [sq] at c
  have lo : 0 ≤ D s.data.e := eff _
  unfold Configuration.contact at bit
  have h : D s.data.e = 0 := by omega
  exact ⟨_, by rw [lift, h, zero_smul, add_zero], zero⟩

private theorem strictOfZero (w : weight k s.data.e = 1)
    (eff : 0 ≤ D) (nef : ∀ i, 0 ≤ row A.regular i H)
    (one : A.regular.pairing (exceptional s) H = 1)
    (z : A.regular.pairing D H = 0)
    (old : RationalPrime B (s.data.push D)) : RationalPrime A D := by
  obtain ⟨i, eq, genus⟩ := old
  have lift := primeLift s eq
  have c := congrArg (fun U ↦ A.regular.pairing U H) lift
  rw [z, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, one,
    mul_one] at c
  have lo : 0 ≤ D s.data.e := eff _
  have nn : 0 ≤ A.regular.pairing (primeDiv (s.data.strict i)) H := nef _
  have h : D s.data.e = 0 := by omega
  exact ⟨_, by rw [lift, h, zero_smul, add_zero], (Configuration.strictGenus s w i genus).1⟩

omit [IsAlgClosed k] in
theorem lastPrime {L} (last : t.transforms.getLast? = some L) : RationalPrime A L := by
  cases t with
  | base => simp [transforms] at last
  | step s _ _ =>
    simp only [transforms, List.getLast?_append, List.getLast?_singleton, List.getLast?_map,
      Option.some_or, Option.some.injEq] at last
    subst L
    exact ⟨_, rfl, ((first_kind_iff A.regular _).mp s.data.first).1⟩

omit [IsAlgClosed k] in
private theorem pushDegree (L : SchemeWeilDivisor B.X) :
    B.regular.pairing L (s.data.push H) = A.regular.pairing (pull s L) H := by
  rw [pairing_comm, ← s.data.projection L (line s L), pairing_comm]

omit [IsAlgClosed k] in
private theorem pushPos (hd : 0 ≤ D) : 0 ≤ s.data.push D := fun j ↦ hd (s.data.strict j)

/-- Consecutive nested transforms differ by a single rational curve when
each centre has degree one. Later blowups preserve that curve by nefness. -/
theorem chainPrime (nef : ∀ i, 0 ≤ row A.regular i H)
    (ones : ∀ L ∈ t.transforms, A.regular.pairing L H = 1) :
    t.transforms.IsChain (fun L J ↦ J ≤ L → RationalPrime A (L - J)) := by
  induction t with
  | base => simp [transforms]
  | @step X Y Z s w u ih =>
    rw [transforms] at ones ⊢
    have old (L) (h : L ∈ u.transforms) : X.regular.pairing (pull s L) H = 1 :=
      ones _ (List.mem_append_left _ (List.mem_map_of_mem h))
    apply List.IsChain.append _ (List.isChain_singleton _)
    · intro L hl J hj le
      simp only [List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hl
      obtain ⟨K, hk, rfl⟩ := hl
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hj
      subst J
      apply strictOfOne s w (sub_nonneg.mpr le)
      · rw [map_sub, row, orthogonal, square s w]
        decide
      rw [map_sub, push, Transform.exceptional, s.data.erase, sub_zero]
      exact lastPrime hk
    · rw [List.isChain_map]
      refine List.IsChain.imp_of_mem_imp ?_ (ih (s.push_nef nef) (fun L h ↦
        (pushDegree s L).trans (old L h)))
      intro L J hl hj prime le
      apply strictOfZero s w (sub_nonneg.mpr le) nef (ones _ (by simp))
      · rw [map_sub, LinearMap.sub_apply, old L hl, old J hj, sub_self]
      have h := pushPos s (sub_nonneg.mpr le)
      rw [map_sub, push, push] at h ⊢
      exact prime (sub_nonneg.mp h)

/-- The strict transform of the original fibre loses one copy of each of
the first two exceptional divisors. Its degree is then exhausted. -/
theorem originalPrime (nef : ∀ i, 0 ≤ row A.regular i H)
    (ones : ∀ L ∈ t.transforms, A.regular.pairing L H = 1)
    (orth : ∀ L ∈ t.transforms, A.regular.pairing L D = 0)
    (two : A.regular.pairing D H = 2) (base : RationalPrime B (t.down D))
    (eff : 0 ≤ D - (t.transforms.take 2).sum) :
    RationalPrime A (D - (t.transforms.take 2).sum) := by
  induction t with
  | base => simpa [transforms, down] using base
  | @step X Y Z s w u ih =>
    rw [transforms] at ones orth eff ⊢
    have last : X.regular.pairing (exceptional s) D = 0 := orth _ (by simp)
    have eq : pull s (s.data.push D) = D := by
      rw [decompose s w, row, last, zero_smul, add_zero]
    have old := ih (s.push_nef nef) (D := s.data.push D)
      (fun L h ↦ (pushDegree s L).trans (ones _ (List.mem_append_left _ (List.mem_map_of_mem h))))
      (fun L h ↦ by
        rw [← pair s, eq]
        exact orth _ (List.mem_append_left _ (List.mem_map_of_mem h)))
      (by rw [pushDegree, eq, two]) base
    have image (ls : List (SchemeWeilDivisor Y.X)) :
        s.data.push (ls.map (pull s)).sum = ls.sum := by
      simp [map_list_sum, List.map_map, Function.comp_def, push]
    by_cases h : 2 ≤ u.transforms.length
    · rw [List.take_append_of_le_length (by simpa using h), ← List.map_take] at eff ⊢
      have pos := pushPos s eff
      rw [map_sub, image] at pos
      apply strictOfZero s w eff nef (ones _ (by simp))
      · rw [map_sub, LinearMap.sub_apply, two]
        have aux (ls : List (SchemeWeilDivisor X.X))
            (ok : ∀ L ∈ ls, X.regular.pairing L H = 1) :
            X.regular.pairing ls.sum H = ls.length := by
          induction ls with
          | nil => simp
          | cons L ls ind =>
            rw [List.sum_cons, map_add, LinearMap.add_apply, ok _ (by simp),
              ind (fun J hj ↦ ok J (by simp [hj])), List.length_cons, Nat.cast_add, Nat.cast_one,
              add_comm]
        rw [aux _ (by
          intro L hl
          apply ones
          rw [List.map_take] at hl
          exact List.mem_append_left _ (List.mem_of_mem_take hl)),
          List.length_map, List.length_take, min_eq_left h]
        norm_num
      rw [map_sub, image]
      exact old pos
    · rw [List.take_of_length_le (by simp; omega), List.sum_append, List.sum_singleton] at eff ⊢
      have pos := pushPos s eff
      rw [map_sub, map_add, image, Transform.exceptional, s.data.erase, add_zero] at pos
      apply strictOfOne s w eff
      · rw [map_sub, map_add, row, last, square s w]
        have z (ls : List (SchemeWeilDivisor Y.X)) :
            X.regular.pairing (exceptional s) (ls.map (pull s)).sum = 0 := by
          simp [map_list_sum, List.map_map, Function.comp_def, orthogonal]
        rw [z]
        decide
      rw [map_sub, map_add, image, Transform.exceptional, s.data.erase, add_zero]
      rw [List.take_of_length_le (by omega)] at old
      exact old pos

end Surfaces.Geonormal.PointSequence
