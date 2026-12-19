/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.Modification

/-! # Termination of blowdowns by orthogonal negative classes -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red

universe u

structure Model (k : Type u) [Field k] where
  X : Scheme.{u}
  over : X.Over (Spec (.of k))
  regular : letI := over; RegularSurface k X
  K : SchemeWeilDivisor X
  serre : letI := over; regular.SerreTheory K

namespace Model

open RegularSurface

variable {k : Type u} [Field k] {A B : Model k}

instance (A : Model k) : A.X.Over (Spec (.of k)) := A.over
instance (A : Model k) : IsIntegral A.X := A.regular.integral

@[expose] def square (A : Model k) := A.regular.pairing A.K A.K

def Family (A : Model k) (n : ℕ) : Prop :=
  ∃ v : Fin n → SchemeWeilDivisor A.X, (∀ i, A.regular.pairing (v i) (v i) < 0) ∧
    ∀ i j, i ≠ j → A.regular.pairing (v i) (v j) = 0

structure Step (A B : Model k) where
  f : A.X ⟶ B.X
  data : Blowdown A.regular B.regular f
  modification : IsModification f
  over : f.IsOver (Spec (.of k))
  canonical : ∀ L, A.regular.line L = pullback f (B.regular.line B.K) →
    ∃ a : ℤ, A.regular.line A.K = A.regular.line (L + Finsupp.single data.e a)

def Step.birational (s : Step A B) : A.X.functionField ≃ₐ[k] B.X.functionField :=
  let _ := s.modification
  let _ := s.over
  Modification.equiv k s.f

theorem Step.raise (s : Step A B) {n : ℕ} : B.Family n → A.Family (n + 1) := by
  rintro ⟨v, neg, ortho⟩
  choose L rep image using fun i ↦ s.data.lift (v i)
  let E : SchemeWeilDivisor A.X := Finsupp.single s.data.e 1
  have zero (i) : A.regular.pairing E (L i) = 0 := s.data.contracted.zero (rep i)
  have pair (i j) : A.regular.pairing (L i) (L j) = B.regular.pairing (v i) (v j) := by
    rw [s.data.projection _ (rep j), image]
  refine ⟨Fin.cons E L, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, E, pairing_single, one_mul,
        exceptional_self A.regular _ s.data.first]
      exact neg_neg_of_pos (A.regular.weight_positive _)
    | succ i => simpa only [Fin.cons_succ, pair] using neg i
  intro i j ne
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (ne rfl).elim
  · simp only [Fin.cons_zero, Fin.cons_succ, zero]
  · rw [pairing_comm]
    simp only [Fin.cons_zero, Fin.cons_succ, zero]
  simp only [Fin.cons_succ, pair]
  exact ortho _ _ (fun eq ↦ ne (congrArg Fin.succ eq))

/-- The image of the intersection pairing is the group of numerical classes. -/
theorem rank_bound (A : Model k) (finite : Module.Finite ℤ (LinearMap.range A.regular.pairing)) :
    ¬ A.Family (Module.finrank ℤ (LinearMap.range A.regular.pairing) + 1) := by
  rintro ⟨v, neg, ortho⟩
  have ind : LinearIndependent ℤ (A.regular.pairing.rangeRestrict ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro g eq i
    have rel := congrArg (LinearMap.range A.regular.pairing).subtype eq
    simp only [map_sum, map_smul, map_zero, Function.comp_apply, Submodule.subtype_apply] at rel
    change ∑ j, g j • A.regular.pairing (v j) = 0 at rel
    have e := DFunLike.congr_fun rel (v i)
    rw [LinearMap.sum_apply, Finset.sum_eq_single i] at e
    · rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at e
      exact (mul_eq_zero.mp e).resolve_right (neg i).ne
    · intro j _ ne
      rw [LinearMap.smul_apply, ortho j i ne, smul_zero]
    · simp
  have bound := ind.fintype_card_le_finrank
  rw [Fintype.card_fin] at bound
  exact (Nat.not_succ_le_self _) bound

def Terminal (A : Model k) : Prop := ¬ ∃ B, Nonempty (Step A B)

@[expose] def Reaches := Relation.ReflTransGen (fun A B : Model k ↦ Nonempty (Step A B))

/-- Only the starting surface needs a bound. Each step lowers it by one. -/
theorem terminate (A : Model k) (n : ℕ) (bound : ¬ A.Family n) :
    ∃ B, A.Reaches B ∧ B.Terminal ∧ Nonempty (A.X.functionField ≃ₐ[k] B.X.functionField) ∧
      Contractions k A.square B.square := by
  induction n generalizing A with
  | zero => exact (bound ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩).elim
  | succ n ih =>
    by_cases term : A.Terminal
    · exact ⟨A, .refl, term, ⟨.refl⟩, .refl _⟩
    obtain ⟨B, ⟨s⟩⟩ := Classical.byContradiction term
    obtain ⟨C, reach, stop, ⟨e⟩, tail⟩ := ih B (fun v ↦ bound (s.raise v))
    exact ⟨C, Relation.ReflTransGen.head ⟨s⟩ reach, stop, ⟨s.birational.trans e⟩,
      (s.data.step A.serre s.canonical tail).1⟩

end Model

end Surfaces.Red
