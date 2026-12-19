/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Main

/-! # Orders of numerically trivial lines in every characteristic

In the geometrically normal case the group has at most two elements.
In the other case we retain the prime exponent before taking the
common multiple. This excludes individual orders such as six or ten.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} {ω : InvertibleSheaf X} {L : LineBundleClass X}

/-- Over a perfect field one can use the geometric fiber itself. -/
theorem perfect_alternatives [PerfectField k]
    (base : CanonicalBaseChange k (AlgebraicClosure k))
    (formula : NoetherFormula (AlgebraicClosure k))
    (change : AlbaneseChange k (AlgebraicClosure k))
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (alb : TrivialAlbanese k X) (line : NumTrivial k X L) : L = 1 ∨ L = mk ω := by
  let K := AlgebraicClosure k
  let _ := Extend.over k K X
  have := h.proper
  have := h.integral
  have := (projective h).geomNormal.integral h
  have r := Extend.perfect K h
  have := r.proper
  have u := num.over (Extend.fst k K X) (Extend.square k K X).w
  rw [pullback_mk] at u
  have c := base h ω can
  have pos := noether_positive formula r c (change h.constants alb) u
  have eff : ∀ i, 0 ≤ (0 : SchemeWeilDivisor (Extend k K X)) i := fun _ ↦ le_rfl
  have inj := field_injective (Extend.square k K X)
  rcases picard_alternatives r c pos eff (by rw [r.line_zero, mul_one]; exact u)
      (line.over (Extend.fst k K X) (Extend.square k K X).w) with one | ⟨-, same⟩
  · exact Or.inl (inj (one.trans (pullback_one _).symm))
  · exact Or.inr (inj (same.trans (pullback_mk ..).symm))

variable [CharP k p] (pos : ∀ [Fact p.Prime], MainInputs.{u} p)
  (zero : p = 0 → CanonicalBaseChange k (AlgebraicClosure k))
  (formula : NoetherFormula (AlgebraicClosure k))
  (change : AlbaneseChange k (AlgebraicClosure k))

include pos zero formula change

theorem normal_order (h : RegularSurface k X) (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) (alb : TrivialAlbanese k X) (n : GeomNormal k X)
    (line : NumTrivial k X L) : L = 1 ∨ L = mk ω := by
  rcases CharP.char_is_prime_or_zero k p with hp | hp
  · have : Fact p.Prime := ⟨hp⟩
    exact normal_alternatives pos.normal (pos.ruling k) (pos.euler k)
      formula change h can num n alb line
  have : CharP k 0 := hp ▸ inferInstanceAs (CharP k p)
  have := CharP.charP_to_charZero k
  exact perfect_alternatives (zero hp) formula change h can num alb line

theorem normal_card (h : RegularSurface k X) (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) (alb : TrivialAlbanese k X) (n : GeomNormal k X) :
    let _ := h.proper
    (picNum k X : Set (LineBundleClass X)).encard ≤ 2 := by
  intro _
  have sub : (picNum k X : Set (LineBundleClass X)) ⊆ {1, mk ω} := by
    intro M m
    exact normal_order pos zero formula change h can num alb n (mem_picNum.mp m)
  apply (Set.encard_le_encard sub).trans
  exact (Set.encard_insert_le {mk ω} 1).trans (by rw [Set.encard_singleton]; exact le_rfl)

/-- Eff, Corollary `cor:torsion-all-characteristics`. -/
theorem picard_bound : PicardBound k X p := by
  intro h ω can test alb L line
  have := h.proper
  have num := (numTrivial_mk ω).mpr test
  suffices a : AllowedOrder p (orderOf L) from ⟨a, a.pow_thirty⟩
  by_cases n : GeomNormal k X
  · have alt := fun {M} (m : NumTrivial k X M) ↦
      normal_order pos zero formula change h can num alb n m
    exact allowed_of_square (square_of_two (alt line) (alt (line.pow 2)))
  rcases CharP.char_is_prime_or_zero k p with hp | hp
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨pow, large⟩ := caseC pos.toNonnormalInputs h can num n alb line
    exact allowed_of_prime hp pow large
  have : CharP k 0 := hp ▸ inferInstanceAs (CharP k p)
  have := CharP.charP_to_charZero k
  exact (n (projective h).geomNormal).elim

end Surfaces.Eff
