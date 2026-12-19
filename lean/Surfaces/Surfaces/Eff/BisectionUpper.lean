/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BisectionLower

/-! # Bounding poles of a quadratic coordinate by differentiation

Maximize the degree of an effective divisor whose doubled pullback
fits in the chosen member away from the exceptional locus. A pole
exceeding this maximum would allow one more closed point.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Canonical

variable {k : Type u} [Field k] {S B Y : Scheme.{u}}

section

variable [IsIntegral S] [IsNoetherian S] [IsIntegral B] [IsNoetherian B]
  {D P : SchemeWeilDivisor S} {μ : S ⟶ Y} {g : S ⟶ B} [IsDominant g]

@[expose] def FitsTwice (μ : S ⟶ Y) (g : S ⟶ B) [IsDominant g]
    (H : SchemeWeilDivisor S) (N : SchemeWeilDivisor B) : Prop :=
  0 ≤ N ∧ ∀ (i : CodimensionOnePoint S), ¬ IsClosed {μ (i : S)} →
    ∀ j : CodimensionOnePoint B, g i = j → ∀ e : ℤ, 0 < e →
      (∀ w : B.functionField, S.ord (g.functionFieldMap.hom w) (i : S) = e * B.ord w (j : B)) →
      e * (2 * N j) ≤ H i

variable [S.Over (Spec (.of k))] [B.Over (Spec (.of k))] [IsNormalScheme B]
  [CharP k 2] {d : Derivation ℤ S.functionField S.functionField} {a : k}
  {N : SchemeWeilDivisor B}

theorem FitsTwice.extend (over : g ≫ B ↘ Spec (.of k) = S ↘ Spec (.of k))
    (fit : FitsTwice μ g (D + P) N) (der : BoundedAt μ D d)
    (nz : d (algebraMap k S.functionField a) ≠ 0)
    (ord : ∀ i : CodimensionOnePoint S, P i = S.ord (d (algebraMap k S.functionField a)) (i : S))
    (j : CodimensionOnePoint B) {u v : B.functionField}
    (reg : 0 ≤ B.ord (u ^ 2 + v ^ 2 * algebraMap k B.functionField a) (j : B))
    (low : B.ord v (j : B) + N j < 0) : FitsTwice μ g (D + P) (N + primeDiv j) := by
  have := charP_of_injective_ringHom (algebraMap k S.functionField).injective 2
  have : g.IsOver (Spec (.of k)) := ⟨over⟩
  refine ⟨add_nonneg fit.1 (Finsupp.single_nonneg.mpr zero_le_one),
    fun i nc t eq e pos scale ↦ ?_⟩
  by_cases jt : t = j
  swap
  · rw [Finsupp.add_apply, primeDiv, Finsupp.single_eq_of_ne jt, add_zero]
    exact fit.2 i nc t eq e pos scale
  subst t
  let w := u ^ 2 + v ^ 2 * algebraMap k B.functionField a
  have pole : v ≠ 0 := by
    intro hv
    simp only [hv, Scheme.ord_zero, Pi.zero_apply, zero_add] at low
    exact low.not_ge (fit.1 j)
  have h := pow_ne_zero 2 ((map_ne_zero_iff _ g.functionFieldMap.hom.injective).mpr pole)
  have hw : w ∈ ringAt (g i) := by
    rw [eq]
    exact (mem_localRing_iff j _).mpr reg
  have hd : d (g.functionFieldMap.hom w) =
      g.functionFieldMap.hom v ^ 2 * d (algebraMap k S.functionField a) := by
    unfold w
    rw [map_add, map_mul, map_pow, map_pow, g.functionFieldMap_algebraMap k, map_add,
      Derivation.leibniz, derivation_pow_zero (p := 2), derivation_pow_zero (p := 2),
      smul_zero, add_zero, zero_add, smul_eq_mul]
  have ne := hd.trans_ne (mul_ne_zero h nz)
  have bound := der i nc _ (pull_regular g i hw) ne
  rw [hd, Scheme.ord_mul h nz, Scheme.ord_pow, scale, ← ord, Nat.cast_ofNat] at bound
  rw [Finsupp.add_apply, primeDiv, Finsupp.single_eq_same, Finsupp.add_apply]
  have le : N j + 1 ≤ -B.ord v (j : B) := by omega
  nlinarith [mul_le_mul_of_nonneg_left le pos.le]

end

namespace FixedBisection

variable {A : Model k} {r : NegativeRuling k A.X A.K}
  {D P : SchemeWeilDivisor A.X} {i : CodimensionOnePoint A.X} (f : FixedBisection A r D i)
  {μ : A.X ⟶ Y} [IsModification μ] [IsNoetherian Y]
  (amp : ∃ M : LineBundleClass Y, M.IsAmple)
  (minimal : ∀ j : CodimensionOnePoint A.X, IsClosed {μ (j : A.X)} → 0 ≤ row A.regular j A.K)
  (line : A.regular.line P = 1) (eff : 0 ≤ D + P)

include f amp minimal line eff

theorem fits_degree {N : SchemeWeilDivisor r.B} (fit : FitsTwice μ r.g (D + P) N) :
    2 * baseDegree k N ≤ weight k i - (curveGenus k i : ℤ) := by
  obtain ⟨F, c⟩ := curve_pull A.regular r.g ((2 : ℤ) • N)
  have le : ∀ t : CodimensionOnePoint A.X, ¬ IsClosed {μ (t : A.X)} → F t ≤ (D + P) t := by
    intro t nc
    rcases generic_or_closed k (r.g t) with gen | cl
    · rw [c.horizontal t gen]
      exact eff t
    let j : CodimensionOnePoint r.B := ⟨_, closed_codim k cl⟩
    obtain ⟨e, pos, eq, scale⟩ := c.special t j rfl
    rw [eq, Finsupp.smul_apply, smul_eq_mul]
    exact fit.2 t nc j rfl e pos scale
  have hi := f.bound_off amp minimal line c (zsmul_nonneg fit.1 (by decide)) le
  rwa [map_zsmul, smul_eq_mul] at hi

theorem quadratic_bound [CharP k 2] {d : Derivation ℤ A.X.functionField A.X.functionField}
    {a : k} (der : BoundedAt μ D d) (nz : d (algebraMap k A.X.functionField a) ≠ 0)
    (ord : ∀ i : CodimensionOnePoint A.X,
      P i = A.X.ord (d (algebraMap k A.X.functionField a)) (i : A.X)) :
    ∃ N : SchemeWeilDivisor r.B, 0 ≤ N ∧
      2 * baseDegree k N ≤ weight k i - (curveGenus k i : ℤ) ∧
      ∀ (j : CodimensionOnePoint r.B) (u v : r.B.functionField),
        0 ≤ r.B.ord (u ^ 2 + v ^ 2 * algebraMap k r.B.functionField a) (j : r.B) →
        0 ≤ r.B.ord v (j : r.B) + N j := by
  let R (m : ℤ) := ∃ N, FitsTwice μ r.g (D + P) N ∧ baseDegree k N = m
  have upper : ∃ b, ∀ m, R m → m ≤ b := by
    refine ⟨(weight k i - (curveGenus k i : ℤ)) / 2, ?_⟩
    rintro m ⟨N, fit, rfl⟩
    have := f.fits_degree amp minimal line eff fit
    omega
  have zero : R 0 := by
    refine ⟨0, ⟨le_rfl, fun t _ j _ e _ _ ↦ ?_⟩, map_zero _⟩
    simpa using (show 0 ≤ (D + P) t from eff t)
  obtain ⟨_, ⟨N, fit, rfl⟩, top⟩ := Int.exists_greatest_of_bdd upper ⟨_, zero⟩
  refine ⟨N, fit.1, f.fits_degree amp minimal line eff fit, fun j u v reg ↦ ?_⟩
  by_contra! low
  have h := top _ ⟨_, fit.extend r.base der nz ord j reg low, rfl⟩
  rw [map_add] at h
  have := base_point_pos k j
  omega

end FixedBisection

end Surfaces.Eff
