/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.ModN
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Finiteness modulo doubles under a homomorphism with finitely generated kernel -/

public section
noncomputable section

namespace Surfaces.Red.Kummer

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Finitely many representatives suffice up to addition of doubles. -/
@[expose] def FiniteDoubles (A : Type*) [AddCommGroup A] : Prop :=
  ∃ s : Set A, s.Finite ∧ ∀ x : A, ∃ a ∈ s, ∃ y, x = a + 2 • y

theorem finiteDoubles_iff : FiniteDoubles A ↔ Finite (ModN A 2) := by
  let P := LinearMap.range (LinearMap.lsmul ℤ A (2 : ℕ))
  change FiniteDoubles A ↔ Finite (A ⧸ P)
  constructor
  · rintro ⟨s, hs, rep⟩
    have := hs.to_subtype
    apply Finite.of_surjective (fun a : s ↦ P.mkQ a.val)
    intro x
    obtain ⟨b, rfl⟩ := P.mkQ_surjective x
    obtain ⟨a, ha, y, rfl⟩ := rep b
    refine ⟨⟨a, ha⟩, ?_⟩
    have eq : P.mkQ (2 • y) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact ⟨y, (two_zsmul y).trans (two_nsmul y).symm⟩
    rw [map_add, eq, add_zero]
  · intro fin
    choose g hg using P.mkQ_surjective
    refine ⟨Set.range g, Set.finite_range g, fun x ↦ ?_⟩
    have mem : x - g (P.mkQ x) ∈ P := by
      apply (Submodule.Quotient.mk_eq_zero P).mp
      change P.mkQ _ = 0
      rw [map_sub, hg, sub_self]
    obtain ⟨y, hy⟩ := mem
    refine ⟨_, ⟨P.mkQ x, rfl⟩, y, ?_⟩
    have eq : 2 • y = x - g (P.mkQ x) := ((two_zsmul y).trans (two_nsmul y).symm).symm.trans hy
    rw [eq, add_sub_cancel]

theorem FiniteDoubles.map {f : A →+ B} (h : FiniteDoubles A) (onto : Function.Surjective f) :
    FiniteDoubles B := by
  obtain ⟨s, hs, rep⟩ := h
  refine ⟨f '' s, hs.image _, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := onto y
  obtain ⟨a, ha, z, rfl⟩ := rep x
  exact ⟨_, ⟨a, ha, rfl⟩, f z, by rw [map_add, map_nsmul]⟩

/-- The only extra representatives needed upstairs come from the kernel modulo doubles. -/
theorem finiteDoubles_iff_range (f : A →ₗ[ℤ] B) (fg : Module.Finite ℤ f.ker) :
    FiniteDoubles A ↔ FiniteDoubles f.range := by
  refine ⟨fun h ↦ h.map (f := f.rangeRestrict.toAddMonoidHom) f.surjective_rangeRestrict, ?_⟩
  rintro ⟨s, hs, rep⟩
  obtain ⟨t, ht, kerRep⟩ := (finiteDoubles_iff (A := f.ker)).mpr inferInstance
  choose g hg using f.surjective_rangeRestrict
  have lift (y : f.range) : f (g y) = y.val := congrArg Subtype.val (hg y)
  refine ⟨Set.image2 (fun a b ↦ g a + b.val) s t, hs.image2 _ ht, fun x ↦ ?_⟩
  obtain ⟨a, ha, y, eq⟩ := rep (f.rangeRestrict x)
  have mem : x - (g a + 2 • g y) ∈ f.ker := by
    rw [LinearMap.mem_ker, map_sub, map_add, map_nsmul, lift, lift, sub_eq_zero]
    exact congrArg Subtype.val eq
  obtain ⟨b, hb, z, e⟩ := kerRep ⟨_, mem⟩
  refine ⟨_, ⟨a, ha, b, hb, rfl⟩, g y + z.val, ?_⟩
  have diff : x - (g a + 2 • g y) = b.val + 2 • z.val := congrArg Subtype.val e
  rw [sub_eq_iff_eq_add.mp diff]
  rw [smul_add]
  dsimp only
  ac_rfl

end Surfaces.Red.Kummer
