/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.UniformDerivative
public import Surfaces.Eff.ProductVanishing

/-! # Frobenius detection on principal parts uniformly over all normal modifications -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Canonical Modification SchemeWeilDivisor Scheme.Modules

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
  [IsNormalScheme Y] [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]

include k in
/-- A fixed pole bound cannot accommodate arbitrarily large vanishing along a prime. -/
theorem system_eventually_empty (amp : HasAmpleLine Y) (E H : SchemeWeilDivisor Y)
    (pos : 0 ≤ H) (hit : ∃ t, 0 < H t) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∀ z, InSystem (E - m • H) z → z = 0 := by
  classical
  let _ : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  let V (m : ℕ) := systemSpace k (E - m • H)
  have fin (m) : Module.Finite k (V m) := by
    have := WeilCoherence.coherent (E - m • H)
    obtain ⟨e⟩ := systemSpace_equiv k (E - m • H)
    have := amp.finite (k := k) (E - m • H).sheaf 0
    exact Module.Finite.equiv e
  have anti : Antitone V := by
    intro i j ij z hz
    rw [show V _ = _ from rfl, mem_systemSpace] at hz ⊢
    intro nz t
    have v := hz nz t
    have le : (i : ℤ) * H t ≤ (j : ℤ) * H t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ij) (pos t)
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul] at v ⊢
    omega
  have ex : ∃ d : ℕ, ∃ n, Module.finrank k (V n) = d := ⟨_, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec ex
  have eq (m : ℕ) (le : n ≤ m) : V m = V n :=
    Submodule.eq_of_le_of_finrank_le (anti le) (hn.le.trans (Nat.find_min' ex ⟨m, rfl⟩))
  obtain ⟨t, ht⟩ := hit
  refine ⟨n, fun m le z hz ↦ ?_⟩
  by_contra nz
  have mem : z ∈ V n := (eq m le) ▸ (mem_systemSpace k _).mpr hz
  let l := n + (Y.ord z (t : Y) + E t).toNat + 1
  have a := (mem_systemSpace k (E - l • H)).mp
    (show z ∈ V l by rw [eq l (by unfold l; omega)]; exact mem) nz t
  rw [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul] at a
  have b : (l : ℤ) ≤ (l : ℤ) * H t := le_mul_of_one_le_right (by omega) ht
  unfold l at b a
  omega

variable {W : Scheme.{u}} [IsIntegral W] [IsNoetherian W] [IsNormalScheme W]
  {p : ℕ}

private theorem local_root {B : SchemeWeilDivisor W} {a : W.functionField}
    (c : AlphaClass p B a) : RootPresentation p B a := by
  intro i
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨u, hu⟩ := exists_orderAt_eq i (B i)
  rw [orderAt_apply] at hu
  obtain ⟨U, m, w, hw⟩ := c.bound i
  let r : W.functionField := u.toMul
  have nr : r ≠ 0 := u.toMul.ne_zero
  have nz := sub_ne_zero.mpr (c.nonpower w)
  refine ⟨r, (a - w ^ p) / r ^ p, w, nr, hu, ?_, ?_⟩
  · rw [mem_localRing_iff, Scheme.ord_div _ nz (pow_ne_zero _ nr), Scheme.ord_pow,
      show W.ord r (i : W) = B i from hu]
    have h := hw nz i m
    rw [Finsupp.smul_apply, nsmul_eq_mul] at h
    exact sub_nonneg.mpr h
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ nr), sub_add_cancel]

include k in
/-- No nonpower can have local p-th power approximations this accurate.
The threshold is chosen on Y before W, the modification, and its divisor. -/
theorem uniform_no_alpha (amp : HasAmpleLine Y) (H : SchemeWeilDivisor Y)
    (pos : 0 ≤ H) (hit : ∃ t, 0 < H t) (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∀ {W : Scheme.{u}} [IsIntegral W] [IsNoetherian W]
      [IsNormalScheme W] (π : W ⟶ Y) [IsModification π] (B : SchemeWeilDivisor W),
      (∀ i, B (strictPrime π i) = (m • H) i) → ∀ a, ¬ AlphaClass p B a := by
  obtain ⟨E, hE⟩ := uniform_derivatives (k := k) (Y := Y) p
  obtain ⟨n, hn⟩ := system_eventually_empty (k := k) amp E H pos hit
  refine ⟨n, ?_⟩
  intro m le W _ _ _ π _ B coeff a cls
  obtain ⟨z, rfl⟩ := (Modification.bijective π).2 a
  have np (b : Y.functionField) : z ≠ b ^ p := by
    rintro rfl
    exact cls.nonpower _ (map_pow _ _ _)
  obtain ⟨d, nz, bound⟩ := hE z np
  have := charP_of_injective_ringHom (algebraMap k Y.functionField).injective p
  apply nz
  apply hn m le
  intro _ i
  obtain ⟨u, v, w, nu, val, reg, eq⟩ := RootPresentation.strict π (local_root cls) i
  have dz : d z = u ^ p * d v := by
    rw [eq, map_add, Derivation.leibniz, derivation_pow_zero (p := p),
      derivation_pow_zero (p := p), smul_zero, add_zero, add_zero, smul_eq_mul]
  have nv : d v ≠ 0 := fun zero ↦ nz (dz.trans (by rw [zero, mul_zero]))
  have hv := bound i v reg nv
  have hpos : 0 ≤ (m • H) i := (show (0 : SchemeWeilDivisor Y) ≤ m • H from
    nsmul_nonneg pos m) i
  have big : (m • H) i ≤ (p : ℤ) * (m • H) i :=
    le_mul_of_one_le_left hpos (by exact_mod_cast (Fact.out : p.Prime).one_le)
  rw [dz, Scheme.ord_mul (pow_ne_zero _ nu) nv, Scheme.ord_pow, val, coeff, Finsupp.sub_apply]
  omega

end Surfaces.Eff
