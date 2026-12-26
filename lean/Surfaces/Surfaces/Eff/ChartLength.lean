/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartReduction

/-! # Strict colength drop for a quadratic transform on an affine chart -/

public section

open IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
  {x y : R} {t : B} {I : Ideal R} {d : ℕ}

local notation "φ" => algebraMap R B

/-- Divide out the exceptional parameter to order d. -/
@[expose] def residual (I : Ideal R) (u : B) (d : ℕ) : Ideal B :=
  (I.map φ).colon {u ^ d}

theorem mem_residual {b u : B} :
    b ∈ residual I u d ↔ b * u ^ d ∈ I.map φ :=
  Submodule.mem_colon_singleton

private theorem mul_embedding (I : Ideal R) (u : B) (d : ℕ) :
    ∃ f : (B ⧸ residual I u d) →ₗ[R] B ⧸ I.map φ, Function.Injective f ∧
      ∀ b : B, f (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (b * u ^ d) := by
  let J := residual I u d
  let K := I.map φ
  let g := K.mkQ.comp (LinearMap.mulRight B (u ^ d))
  have le : J ≤ LinearMap.ker g := by
    intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_residual.mp hb)
  refine ⟨(J.liftQ g le).restrictScalars R, ?_, fun _ ↦ rfl⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact fun h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
    (mem_residual.mpr (Ideal.Quotient.eq_zero_iff_mem.mp h))

variable [IsLocalRing R]
local notation "𝔪" => maximalIdeal R

/-- Over the whole chart the residual quotient has smaller length even
when measured over the original local ring, retaining residue degrees. -/
theorem length_drop [IsNoetherianRing R] [IsArtinianRing (R ⧸ I)]
    (gen : 𝔪 = Ideal.span {x, y}) (chart : φ x * t = φ y)
    (mono : Algebra.adjoin R {t} = ⊤) (proper : I ≠ ⊤)
    (order : I ≤ 𝔪 ^ d) (maximal : ¬ I ≤ 𝔪 ^ (d + 1)) :
    Module.length R (B ⧸ residual I (φ x) d) < Module.length R (R ⧸ I) := by
  have : IsArtinian R (R ⧸ I) := isArtinian_of_surjective_algebraMap
    (R := R ⧸ I) (S := R) Ideal.Quotient.mk_surjective
  let M := Submodule.map I.mkQ (maximalIdeal R)
  have nt : M ≠ ⊤ := by
    rw [show M = _ from rfl, Ne, Submodule.map_mkQ_eq_top,
      sup_eq_right.mpr (le_maximalIdeal proper)]
    exact (inferInstance : (maximalIdeal R).IsMaximal).ne_top
  let K := I.map φ
  let p := (Ideal.Quotient.mkₐ R K).toLinearMap
  let g : (R ⧸ I) →ₗ[R] (B ⧸ K) := I.liftQ (p.comp (Algebra.linearMap R B))
    (fun _ h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φ h))
  let h := g.comp M.subtype
  let N := LinearMap.range h
  have small (a : R) (ha : a ∈ 𝔪) : φ a ∈ N.comap p :=
    ⟨⟨I.mkQ a, a, ha, rfl⟩, rfl⟩
  have kill (a : R) (ha : a ∈ I) (b : B) : φ a * b ∈ N.comap p := by
    have e : p (φ a * b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φ ha))
    exact Submodule.mem_comap.mpr (e.symm ▸ N.zero_mem)
  obtain ⟨f, inj, ef⟩ := mul_embedding I (φ x) d
  have sub (v) : f v ∈ N := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [ef, mul_comm]
    exact chart_reduction gen chart mono order maximal
      (exists_maximalIdeal_pow_le_of_isArtinianRing_quotient I) (N.comap p) small kill b
  exact lt_of_le_of_lt (Module.length_le_of_injective (f.codRestrict N sub)
    (fun _ _ e ↦ inj (congrArg Subtype.val e)))
    (lt_of_le_of_lt (Module.length_le_of_surjective h.rangeRestrict h.surjective_rangeRestrict)
      (Submodule.length_lt nt))

end Surfaces.Eff.QuadraticTransform
