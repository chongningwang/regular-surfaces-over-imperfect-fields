/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RankOneIdeal

/-! # Torsion-free quotients after principalizing an ideal -/

public section

namespace Surfaces.Eff

open Module

variable {R S T : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [AddCommGroup T] [Module S T] [IsTorsionFree S T]

/-- An ideal whose total transform is principal can only generate a nonzero
torsion-free module of rank one freely. This works for an arbitrary injective
ring map and does not require flatness. -/
theorem principal_transform_free [Nontrivial T] (f : R →+* S) (hf : Function.Injective f)
    (I : Ideal R) (nz : I ≠ ⊥) (principal : (I.map f).IsPrincipal)
    (a : I → T) (lin : ∀ (r : R) (x : I), a (r • x) = f r • a x)
    (gen : Submodule.span S (Set.range a) = ⊤) :
    Nonempty (S ≃ₗ[S] T) := by
  obtain ⟨s, eq⟩ := principal.principal
  change I.map f = Ideal.span {s} at eq
  have ne : s ≠ 0 := by
    intro e
    rw [Ideal.span_singleton_eq_bot.mpr e] at eq
    exact nz ((Ideal.map_eq_bot_iff_of_injective hf).mp eq)
  have exists_pair (u : S) (hu : u ∈ I.map f) :
      ∃ t : T, ∀ x : I, u • a x = f x.val • t := by
    change u ∈ Submodule.span S (f '' (I : Set R)) at hu
    induction hu using Submodule.span_induction with
    | mem u h =>
      obtain ⟨y, hy, rfl⟩ := h
      refine ⟨a ⟨y, hy⟩, fun x ↦ ?_⟩
      rw [← lin, ← lin]
      exact congrArg a (Subtype.ext (mul_comm _ _))
    | zero => exact ⟨0, fun x ↦ by rw [zero_smul, smul_zero]⟩
    | add u v _ _ hu hv =>
      obtain ⟨t, ht⟩ := hu
      obtain ⟨w, hw⟩ := hv
      exact ⟨t + w, fun x ↦ by rw [add_smul, ht, hw, smul_add]⟩
    | smul c u _ hu =>
      obtain ⟨t, ht⟩ := hu
      exact ⟨c • t, fun x ↦ by rw [smul_eq_mul, mul_smul, ht, smul_comm]⟩
  obtain ⟨t, ht⟩ := exists_pair s (eq.symm ▸ Ideal.subset_span (Set.mem_singleton s))
  let l := LinearMap.toSpanSingleton S T t
  have full : LinearMap.range l = ⊤ := by
    apply top_unique
    rw [← gen]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    have m : f x.val ∈ I.map f := Ideal.mem_map_of_mem f x.property
    rw [eq, Ideal.mem_span_singleton] at m
    obtain ⟨b, hb⟩ := m
    refine ⟨b, smul_right_injective _ ne ?_⟩
    change s • b • t = s • a x
    rw [ht, hb, mul_smul]
  have sur := LinearMap.range_eq_top.mp full
  have nt : t ≠ 0 := by
    intro e
    obtain ⟨y, hy⟩ := exists_ne (0 : T)
    obtain ⟨b, rfl⟩ := sur y
    change b • t ≠ 0 at hy
    exact hy (by rw [e, smul_zero])
  refine ⟨LinearEquiv.ofBijective l ⟨?_, sur⟩⟩
  apply (injective_iff_map_eq_zero l).mpr
  exact fun b h ↦ (smul_eq_zero.mp (show b • t = 0 from h)).resolve_right nt

end Surfaces.Eff
