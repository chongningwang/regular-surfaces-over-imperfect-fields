/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Affine.Doubles

/-! # Passing through a quotient of odd torsion modulo doubles -/

public section
noncomputable section

namespace Surfaces.Red.Kummer

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private abbrev doubles (A : Type*) [AddCommGroup A] :=
  LinearMap.range (LinearMap.lsmul ℤ A (2 : ℕ))

private theorem mem_doubles {a : A} : a ∈ doubles A ↔ ∃ b, 2 • b = a := by
  constructor <;> rintro ⟨b, rfl⟩ <;> refine ⟨b, ?_⟩
  · exact (two_nsmul b).trans (two_zsmul b).symm
  · exact (two_zsmul b).trans (two_nsmul b).symm

/-- An inclusion whose cokernel is odd torsion induces an isomorphism modulo two. -/
def oddQuotientEquiv (f : A →ₗ[ℤ] B) (inj : Function.Injective f)
    (odd : ∀ b : B, ∃ n : ℕ, Odd n ∧ ∃ a, f a = n • b) :
    ModN A 2 ≃+ ModN B 2 := by
  have sub : doubles A ≤ (doubles B).comap f := by
    intro a ha
    obtain ⟨x, rfl⟩ := mem_doubles.mp ha
    exact mem_doubles.mpr ⟨f x, (map_nsmul f 2 x).symm⟩
  apply AddEquiv.ofBijective ((doubles A).mapQ (doubles B) f sub)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨a, rfl⟩ := (doubles A).mkQ_surjective x
    change (doubles A).mapQ _ f sub (Submodule.Quotient.mk a) = 0 →
      Submodule.Quotient.mk a = 0
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
      mem_doubles, mem_doubles]
    rintro ⟨b, hb⟩
    obtain ⟨n, hn, c, hc⟩ := odd b
    obtain ⟨m, rfl⟩ := hn.exists_bit1
    refine ⟨c - m • a, inj ?_⟩
    rw [map_nsmul, map_sub, map_nsmul, hc, ← hb, add_smul, one_smul, mul_smul,
      smul_comm m 2 b, add_sub_cancel_left]
  · intro y
    obtain ⟨b, rfl⟩ := (doubles B).mkQ_surjective y
    obtain ⟨n, hn, a, ha⟩ := odd b
    obtain ⟨m, rfl⟩ := hn.exists_bit1
    refine ⟨Submodule.Quotient.mk a, ?_⟩
    rw [Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      mem_doubles, ha, add_smul, one_smul, add_sub_cancel_right, mul_smul]
    exact ⟨_, rfl⟩

theorem subsingleton_modTwo_iff : Subsingleton (ModN A 2) ↔ ∀ a : A, ∃ b, a = 2 • b := by
  constructor
  · intro small a
    have eq : (doubles A).mkQ a = 0 := Subsingleton.elim _ _
    obtain ⟨b, hb⟩ := mem_doubles.mp ((Submodule.Quotient.mk_eq_zero _).mp eq)
    exact ⟨b, hb.symm⟩
  · intro half
    have zero (x : ModN A 2) : x = 0 := by
      obtain ⟨a, rfl⟩ := (doubles A).mkQ_surjective x
      obtain ⟨b, h⟩ := half a
      exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_doubles.mpr ⟨b, h.symm⟩)
    exact ⟨fun x y ↦ (zero x).trans (zero y).symm⟩

end Surfaces.Red.Kummer
