/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RulingIndex

/-! # A big integral class of fiber degree one gives a section

Twisting by a closed fiber produces an effective representative. The
difference of the horizontal section and the original divisor has
nonpositive square. This rules out positive genus at index two.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {H K T F : SchemeWeilDivisor X} {d : ℤ}
  {L : LineBundleClass X} {i : CodimensionOnePoint X}

theorem restrict_one (h : RegularSurface k X) (num : NumTrivial k X L)
    (low : (curveGenus k i : ℤ) < weight k i) :
    pullback (prime i).subschemeι L = 1 := by
  let _ := curveOver k i
  have := h.prime_curve i
  obtain ⟨P, eq⟩ := mk_surjective (pullback (prime i).subschemeι L)
  have deg : LineBundleClass.eulerDegree k (mk P) = 0 := by
    rw [eq, ← intersectionNumber_def]
    exact num _ _ rfl (h.curveDim i)
  have pos : 0 < Module.finrank k (Cohomology P.obj 0) := by
    rw [eulerDegree_mk, InvertibleSheaf.eulerDegree_eq_finrank_sub] at deg
    change (Module.finrank k (Cohomology (InvertibleSheaf.trivial (prime i).subscheme).obj 1)
      : ℤ) < Module.finrank k
        (Cohomology (InvertibleSheaf.trivial (prime i).subscheme).obj 0) at low
    omega
  rw [finrank_cohomology_zero_eq_finrank_globalSections] at pos
  have : Nontrivial Γ(P.obj, ⊤) := Module.nontrivial_of_finrank_pos pos
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ(P.obj, ⊤))
  exact eq.symm.trans (degree_zero_section deg s hs)

namespace NegativeRuling

variable (r : NegativeRuling k X K) (th : h.SerreTheory K)

include r th

theorem section_lower (num : NumTrivial k X L) (ne : L ≠ 1)
    (one : horizontalDegree (onPrime r.g i) = 1) :
    weight k i ≤ (curveGenus k i : ℤ) := by
  by_contra! low
  have dom := horizontal_dominant (one.symm ▸ Nat.one_pos : 0 < horizontalDegree (onPrime r.g i))
  have eq := section_norm h r.base (r.descent th num) dom (n := 1)
    (by rw [pow_one, restrict_one h num low])
  rw [one, one_mul, pow_one] at eq
  exact ne eq

theorem chi_twist (f : FullFiber h r.g F d) (one : fiberDegree r.g H = 1) (n : ℕ) :
    chi k (h.line (H + n • F)) = chi k (h.line H) + 2 * n * d := by
  have a := h.riemannRoch th.bounds th.dual (H + n • F)
  have b := h.riemannRoch th.bounds th.dual H
  have z : h.pairing F F = 0 := by rw [f.projection, f.vertical, zero_mul]
  simp only [map_sub, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply,
    nsmul_eq_mul, h.pairing_comm F H, h.pairing_comm F K, z, f.projection, one, r.degree th] at a
  rw [map_sub] at b
  linarith

theorem section_exists (one : fiberDegree r.g H = 1) :
    ∃ i : CodimensionOnePoint X, horizontalDegree (onPrime r.g i) = 1 := by
  obtain ⟨F, M, rep, f⟩ := r.full h
  let n := (chi k (h.line H)).natAbs + 1
  have good : 0 < chi k (h.line (H + n • F)) := by
    rw [r.chi_twist th f one]
    have := le_mul_of_one_le_right (show (0 : ℤ) ≤ 2 * n by positivity)
      (show 1 ≤ eulerDegree k M from f.positive)
    unfold n at *
    omega
  have deg : fiberDegree r.g (H + n • F) = 1 := by
    rw [map_add, map_nsmul, f.vertical, smul_zero, add_zero, one]
  obtain ⟨D, eff, eq | eq⟩ := h.effective_or_dual th.dual _ good
  · have d := (equal_fiberDegree h r.base rep f.positive eq).trans deg
    obtain ⟨i, a, -, ha, pos, le⟩ := horizontal_prime r.g eff (by omega)
    have := le_mul_of_one_le_left (Int.natCast_nonneg (horizontalDegree (onPrime r.g i)))
      (show (1 : ℤ) ≤ a by omega)
    exact ⟨i, by omega⟩
  have d := equal_fiberDegree h r.base rep f.positive eq
  rw [map_sub, deg, r.degree th] at d
  have := fiberDegree_nonneg r.g eff
  omega

end NegativeRuling

variable {A : Model k} {n : ℕ} {D E J : SchemeWeilDivisor A.X}

theorem IndexRelation.ruling_trivial (rel : IndexRelation A D E n)
    (t : NegativeTest A.regular A.K J) (r : NegativeRuling k A.X A.K) (hn : 2 ≤ n)
    {M : LineBundleClass A.X} (num : NumTrivial k A.X M) : M = 1 := by
  obtain ⟨rfl, one, vert⟩ := rel.degree_one t r hn
  obtain ⟨i, hi⟩ := r.section_exists A.serre one
  obtain ⟨F, _, -, f⟩ := r.full A.regular
  have z : fiberDegree r.g (primeDiv i - D) = 0 := by
    rw [map_sub, fiberDegree_prime, hi, one]
    norm_num
  have le := f.nonpositive t A.serre r.negative z
  have away := coeff_zero_of_vertical rel.eff vert
    (hi.symm ▸ Nat.one_pos : 0 < horizontalDegree (onPrime r.g i))
  have nn := away_nonneg A.regular rel.eff away
  have eq := rel.equation i
  rw [Nat.cast_ofNat] at eq
  by_contra ne
  have ge := r.section_lower A.serre num ne hi
  have adj := A.serre.adjunction i
  have big := rel.big
  simp only [map_sub, LinearMap.sub_apply, A.regular.pairing_comm D (primeDiv i)] at le
  change row A.regular i (primeDiv i) - row A.regular i D -
    (row A.regular i D - A.regular.pairing D D) ≤ 0 at le
  rw [row_prime] at le
  omega

end Surfaces.Eff
