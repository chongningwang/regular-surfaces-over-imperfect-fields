/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Statements

/-! # Numerically trivial classes, exact orders and the uniform exponents
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {L M : LineBundleClass X} {p : ℕ}

theorem numTrivial_one : NumTrivial k X 1 := by
  intro C _ _ i _ _ _
  exact intersectionNumber_one _ _

theorem NumTrivial.mul [IsProper (X ↘ Spec (.of k))]
    (h : NumTrivial k X L) (g : NumTrivial k X M) : NumTrivial k X (L * M) := by
  intro C _ _ i _ hi d
  rw [intersectionNumber_mul_of_isClosedImmersion k i hi d, h C i hi d, g C i hi d, add_zero]

theorem NumTrivial.inv [IsProper (X ↘ Spec (.of k))]
    (h : NumTrivial k X L) : NumTrivial k X L⁻¹ := by
  intro C _ _ i _ hi d
  rw [intersectionNumber_inv_of_isClosedImmersion k i hi d, h C i hi d, neg_zero]

theorem NumTrivial.pow [IsProper (X ↘ Spec (.of k))]
    (h : NumTrivial k X L) (n : ℕ) : NumTrivial k X (L ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact numTrivial_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

/-- The group tested by the nef theorem consists of actual line-bundle classes on X. -/
def picNum (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] : Subgroup (LineBundleClass X) where
  carrier := {L | NumTrivial k X L}
  one_mem' := numTrivial_one
  mul_mem' := NumTrivial.mul
  inv_mem' := NumTrivial.inv

@[simp] theorem mem_picNum [IsProper (X ↘ Spec (.of k))] :
    L ∈ picNum k X ↔ NumTrivial k X L := Iff.rfl

/-- Torsion in the Picard group pairs to zero with every curve, including singular ones. -/
theorem torsion_numTrivial [IsProper (X ↘ Spec (.of k))]
    {n : ℕ} (hn : 0 < n) (h : L ^ n = 1) : NumTrivial k X L := by
  intro C _ _ i _ hi d
  have eq : ∀ m : ℕ, intersectionNumber k i (L ^ m) = m * intersectionNumber k i L := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, intersectionNumber_mul_of_isClosedImmersion k i hi d, ih]
      push_cast
      ring
  have hv := eq n
  rw [h, intersectionNumber_one] at hv
  exact (mul_eq_zero.mp hv.symm).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

theorem prime_cases (hp : p.Prime) : p = 2 ∨ p = 3 ∨ p = 5 ∨ 7 ≤ p := by
  have := hp.one_lt
  rcases hp.eq_two_or_odd with h | h <;> omega

theorem pow_multiple {G : Type*} [Monoid G] {g : G} {m n : ℕ} (h : g ^ m = 1) (d : m ∣ n) :
    g ^ n = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one h).trans d)

theorem AllowedOrder.pow_thirty {G : Type*} [Monoid G] {g : G}
    (h : AllowedOrder p (orderOf g)) : g ^ 30 = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  rcases h with h | h | ⟨h | h, e⟩ <;> simp only [*] <;> decide

theorem allowed_of_square {G : Type*} [Monoid G] {g : G}
    (h : g ^ 2 = 1) : AllowedOrder p (orderOf g) := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h) with hh | hh
  · exact .inl hh
  · exact .inr (.inl hh)

theorem allowed_of_prime {G : Type*} [Monoid G] {g : G}
    (hp : p.Prime) (h : g ^ p = 1) (large : 7 ≤ p → g = 1) : AllowedOrder p (orderOf g) := by
  by_cases trivial : g = 1
  · exact .inl (orderOf_eq_one_iff.mpr trivial)
  have : Fact p.Prime := ⟨hp⟩
  have eq := orderOf_eq_prime h trivial
  rcases prime_cases hp with h2 | h3 | h5 | h7
  · exact .inr (.inl (eq.trans h2))
  · exact .inr (.inr ⟨.inl h3, eq⟩)
  · exact .inr (.inr ⟨.inr h5, eq⟩)
  · exact (trivial (large h7)).elim

/-- The exponent 12 works away from characteristic five. In characteristic five the
geometrically normal case must still be included in the uniform exponent. -/
theorem uniform_of_cases (hp : p.Prime) (h : Cases k X p L) :
    L ^ 60 = 1 ∧ (p ≠ 5 → L ^ 12 = 1) := by
  have twelve (h12 : L ^ 12 = 1) : L ^ 60 = 1 ∧ (p ≠ 5 → L ^ 12 = 1) :=
    ⟨pow_multiple h12 (by decide), fun _ ↦ h12⟩
  by_cases normal : GeomNormal k X
  · exact twelve (h.normal normal)
  by_cases alb : TrivialAlbanese k X
  · obtain ⟨large, small⟩ := h.trivial normal alb
    rcases prime_cases hp with h2 | h3 | h5 | h7
    · exact twelve (pow_multiple (small (.inl h2)) (by rw [h2]; decide))
    · exact twelve (pow_multiple (small (.inr (.inl h3))) (by rw [h3]; decide))
    · exact ⟨pow_multiple (small (.inr (.inr h5))) (by rw [h5]; decide),
        fun hne ↦ (hne h5).elim⟩
    · exact twelve (by rw [large h7, one_pow])
  rcases h.positive normal alb with ⟨_, h12⟩ | ⟨_, h6⟩
  · exact twelve h12
  · exact twelve (pow_multiple h6 (by decide))

/-- Assembly of the uniform corollary over the exact field of constants. -/
theorem uniform_exact [CharP k p] (hp : 0 < p) (h : MainTheorem k X p)
    (reg : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω) (zero : TestDegrees k X ω (· = 0)) :
    mk ω ^ 60 = 1 ∧ (p ≠ 5 → mk ω ^ 12 = 1) :=
  uniform_of_cases ((CharP.char_is_prime_or_zero k p).resolve_right hp.ne')
    (h hp reg ω can zero)

section Sharpness

/-- Two witnesses of coprime orders can live over different fields. -/
theorem forces_lcm {G H : Type*} [Monoid G] [Monoid H] {x : G} {y : H}
    {m n N : ℕ} (hx : orderOf x = m) (hy : orderOf y = n) (a : x ^ N = 1)
    (b : y ^ N = 1) : m.lcm n ∣ N := by
  rw [← hx, ← hy]
  exact Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_of_pow_eq_one b)

theorem canonical_lower {n : ℕ} (h4 : 4 ∣ n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) : 60 ∣ n :=
  Nat.lcm_dvd (Nat.lcm_dvd h4 h3) h5

theorem picard_lower {n : ℕ} (h2 : 2 ∣ n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) : 30 ∣ n :=
  Nat.lcm_dvd (Nat.lcm_dvd h2 h3) h5

end Sharpness

end Surfaces.Eff
