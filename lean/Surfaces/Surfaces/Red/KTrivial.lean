/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Connectedness
public import Surfaces.Red.Numerics.Discrepancy
public import Surfaces.Red.Numerics.FiberBound

/-! # The numerical obstruction in Theorem 4.1 of red

The inputs are intersection identities on the resolution and the special fiber, not
a construction of the resolution from a surface. The distinguished index o denotes E₁.
We use natural numbers for nonnegative intersections and clear the denominator p.
-/

public section

namespace Surfaces.Red

/-- The exceptional graph over P, after E₁ has been shown to be a section.
The edge matrix has zero diagonal. The entries of n are minus the self-intersections,
a, c, d are the numerators of the three pullback coefficients, v records intersections
with V, and b is the degree of the chosen closed point. -/
structure SectionData (p : ℕ) (ι : Type*) [Fintype ι] where
  o : ι
  b : ℕ
  genus : ℕ
  n : ι → ℕ
  a : ι → ℕ
  c : ι → ℕ
  d : ι → ℕ
  m : ι → ℕ
  v : ι → ℕ
  edge : ι → ι → ℕ
  diagonal : ∀ i, edge i i = 0
  connected : ∀ j, Relation.ReflTransGen (fun i j ↦ 0 < edge i j) o j
  odd : b % 2 = 1
  negative : ∀ i, 0 < n i
  moving : ℕ
  rest : ℕ
  positiveCoeff : 0 < m o
  fiberEq : (p - 1) * moving + (m o + rest) = 2
  balance : ∀ i, m i * p = a i + (p - 1) * (c i + d i)
  adjunction : p * n o ≤ 2 * p + a o * n o
  sectionEq : (m o - 1) * n o + 2 =
    2 * genus + (p - 1) * (b + v o) + ∑ i, m i * edge i o
  rootCut : c o * n o = p * b + ∑ i, c i * edge i o
  cut : ∀ i j, c i * edge i j ≤ c j * n j
  projection : b * d o = ∑ i, c i * v i

variable {p : ℕ} {ι : Type*} [Fintype ι] (D : SectionData p ι)

/-- A fiber containing an exceptional neighbor. The total intersection is specified
for both values of c₁. For a (-1)-curve, the two final conditions come from intersecting
the anticanonical relation and the pullback of the general fiber, respectively.
The incidence numbers are taken over the ground field. -/
structure SpecialFiber (κ : Type*) [DecidableEq κ] where
  r : ℕ
  components : Finset κ
  curves : Finset κ
  mult : κ → ℕ
  deg : κ → ℕ
  inter : κ → ℕ
  incidence : κ → ι → ℕ
  base : 0 < r
  multiplicity : ∀ i ∈ components, 0 < mult i
  degree : ∀ i ∈ components, 0 < deg i
  total : ∑ i ∈ components, mult i * inter i = r * D.c D.o
  lower : ∀ i ∈ components, 0 < inter i → r * deg i ≤ inter i
  history : FiberHistory mult deg curves
  minimal : curves ⊆ components
  canonical : ∀ i ∈ curves, ∑ j, D.m j * incidence i j = r * deg i
  pullback : ∀ i ∈ curves, ∑ j, D.c j * incidence i j ≤ inter i

namespace SectionData

/-- Apply the generic fiber and section bounds with horizontal degree one. -/
theorem horizontalCoeff (hp : 5 ≤ p) : D.m D.o = 2 := by
  have fiber := (vertical hp D.fiberEq).2
  have adj := D.sectionEq
  have odd := D.odd
  exact (horizontal (degree := 1) (weight := D.b + D.v D.o) (negSelf := D.n D.o)
    (rest := D.rest) hp D.positiveCoeff (by decide) (by omega) (by omega) (by omega)).1

theorem positive (hp : 5 ≤ p) : ∀ i, 0 < D.c i := by
  apply pullback_positive D.c D.n D.edge D.o D.connected _ D.cut
  rw [D.rootCut]
  have := D.odd
  exact Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _

/-- Lemma 4.7(3), the intersection part needed to separate the supports. -/
theorem disjoint (hp : 5 ≤ p) (hd : D.d D.o = 0) (i : ι) : D.v i = 0 := by
  have h := D.projection
  rw [hd, mul_zero] at h
  have hi := Finset.single_le_sum (f := fun j ↦ D.c j * D.v j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  by_contra! hv
  have := Nat.mul_pos (D.positive hp i) (Nat.pos_of_ne_zero hv)
  omega

/-- The graph must have a second vertex adjacent to E₁ in Case (2). -/
theorem has_neighbor (hp : 5 ≤ p) (hc : D.c D.o = 1) (hd : D.d D.o = 0) :
    ∃ i, i ≠ D.o ∧ 0 < D.edge i D.o := by
  by_contra! h
  have hz (i : ι) : D.edge i D.o = 0 := by
    by_cases he : i = D.o
    · rw [he, D.diagonal]
    · exact Nat.eq_zero_of_le_zero (h i he)
  have cut := D.rootCut
  have adj := D.sectionEq
  rw [D.horizontalCoeff hp, show 2 - 1 = (1 : ℕ) by rfl, one_mul] at adj
  simp only [hc, one_mul, hz, mul_zero, Finset.sum_const_zero, add_zero,
    D.disjoint hp hd] at cut adj
  exact neighbor (by omega : 0 < p) D.odd cut adj

end SectionData

/-- Each (-1)-curve meets the general fiber downstairs, by positivity of all cᵢ. -/
theorem SpecialFiber.meets {κ : Type*} [DecidableEq κ] (F : SpecialFiber D κ)
    (hp : 5 ≤ p) {i : κ} (hi : i ∈ F.curves) : 0 < F.inter i := by
  have pos : 0 < ∑ j, D.m j * F.incidence i j := by
    rw [F.canonical i hi]
    exact Nat.mul_pos F.base (F.degree i (F.minimal hi))
  obtain ⟨j, hj, hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp pos
  have h := Nat.mul_pos (D.positive hp j) (Nat.pos_of_mul_pos_left hpos)
  exact lt_of_lt_of_le h ((Finset.single_le_sum (f := fun l ↦ D.c l * F.incidence i l)
    (fun _ _ ↦ Nat.zero_le _) hj).trans (F.pullback i hi))

/-- The numerical conclusion of Theorem 4.1. A neighboring component supplies
a reducible fiber. The hypothesis makes no case distinction on the value of c₁. -/
theorem SectionData.characteristic {κ : Type*} [DecidableEq κ]
    (hp : 5 ≤ p) (gap : p ≠ 6)
    (fiber : (∀ j, D.v j = 0) → ∀ i, i ≠ D.o → 0 < D.edge i D.o → Nonempty (SpecialFiber D κ)) :
    p = 5 ∧ D.c D.o = 2 ∧ D.a D.o = 2 := by
  have balance := D.balance D.o
  rw [D.horizontalCoeff hp] at balance
  have odd := D.odd
  have cut := D.rootCut
  have adj := D.sectionEq
  rw [D.horizontalCoeff hp, show 2 - 1 = (1 : ℕ) by rfl, one_mul] at adj
  obtain ⟨hd, hcases⟩ := classify (v := D.v D.o) (b := D.b) hp gap (D.positive hp D.o)
    (by omega) (D.negative D.o) balance D.adjunction (by omega) (by omega)
  rcases hcases with ⟨hc, _⟩ | ⟨hc, ha, hp'⟩
  · obtain ⟨i, hi, he⟩ := D.has_neighbor hp hc hd
    obtain ⟨F⟩ := fiber (D.disjoint hp hd) i hi he
    have total := F.total
    rw [hc, mul_one] at total
    have data : FiberData F.components F.r F.mult F.deg F.inter :=
      ⟨F.base, F.multiplicity, F.degree, total, F.lower⟩
    exact (data.exclude F.history fun j hj ↦ ⟨F.minimal hj, F.meets D hp hj⟩).elim
  · exact ⟨hp', hc, ha⟩

/-- First step of Proposition 4.9. In the surviving case the section has square
-3 and the other exceptional curves contribute exactly 1/5 to the pullback cut. -/
theorem SectionData.section_square {κ : Type*} [DecidableEq κ]
    (hp : 5 ≤ p) (gap : p ≠ 6)
    (fiber : (∀ j, D.v j = 0) → ∀ i, i ≠ D.o → 0 < D.edge i D.o → Nonempty (SpecialFiber D κ)) :
    D.b = 1 ∧ D.n D.o = 3 ∧ (∑ i, D.c i * D.edge i D.o) = 1 := by
  obtain ⟨hp', hc, ha⟩ := D.characteristic hp gap fiber
  have adj := D.adjunction
  rw [ha] at adj
  have eq := D.sectionEq
  rw [D.horizontalCoeff hp, show 2 - 1 = (1 : ℕ) by rfl, one_mul] at eq
  have odd := D.odd
  obtain ⟨_, hb, _, hn⟩ := small_discrepancy (v := D.v D.o) (b := D.b) hp gap
    (by omega) (D.negative D.o) adj (by omega)
  have cut := D.rootCut
  rw [hc, hb, mul_one] at cut
  omega

/-- The large-characteristic contradiction, allowing the fiber calculation only
after the other components of the anticanonical support have been excluded.
The predicate main marks F_b and the exceptional components over P. -/
theorem SectionData.exclude {κ α : Type*} [DecidableEq κ] {R : α → α → Prop}
    (hp : 7 ≤ p) (history : SupportHistory R) (main : α → Prop)
    (root : α) (hr : main root)
    (separate : (∀ j, D.v j = 0) → ∀ i j, R i j → (main i ↔ main j))
    (fiber : (∀ j, main j) → ∀ i, i ≠ D.o → 0 < D.edge i D.o →
      Nonempty (SpecialFiber D κ)) : False := by
  have h := D.characteristic (by omega) (by omega) fun hv ↦
    fiber (history.exhausts main root hr (separate hv))
  omega

end Surfaces.Red
