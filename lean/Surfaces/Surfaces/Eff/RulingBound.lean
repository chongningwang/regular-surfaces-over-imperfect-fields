/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SectionBounds

/-! # Canonical exponents on the resolved conic ruling

The pullback of the numerically trivial line from the base of the ruling
can be tested on a single multisection. In particular a bisection calls
for the norm even when the extension of function fields is inseparable.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {S Y B : Scheme.{u}} [S.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsNormalScheme B]
  {h : RegularSurface k S} {μ : S ⟶ Y} {K C E : SchemeWeilDivisor S}
  {p m : ℕ} {L : LineBundleClass S} {i : CodimensionOnePoint S} {g : S ⟶ B}

theorem section_norm (h : RegularSurface k S) (base : g ≫ B ↘ Spec (.of k) = S ↘ Spec (.of k))
    (desc : ∃ M, L = pullback g M) (dom : IsDominant (onPrime g i))
    {n : ℕ} (eq : pullback (prime i).subschemeι L ^ n = 1) :
    L ^ (n * horizontalDegree (onPrime g i)) = 1 := by
  let _ := curveOver k i
  have := h.prime_curve i
  have := over_curve_proper (onPrime g i) (k := k) (by rw [onPrime, Category.assoc, base]; rfl)
  obtain ⟨M, rfl⟩ := desc
  rw [pullback_comp] at eq
  rw [← pullback_pow, horizontal_norm (onPrime g i) (L := M) eq, pullback_one]

/-- The tangent input is only tested on genus-one sections disjoint from
the exceptional locus. It says nothing about powers of their normal line. -/
@[expose] def TangentAlongSections (h : RegularSurface k S) (μ : S ⟶ Y) (g : S ⟶ B)
    (C : SchemeWeilDivisor S) : Prop :=
  ∀ i : CodimensionOnePoint S, horizontalDegree (onPrime g i) = 1 →
    (curveGenus k i : ℤ) = weight k i → Clear h μ i →
      TangentMap (normalLine h i) (pullback (prime i).subschemeι (h.line C))⁻¹

/-- The two possible powers on the isolated sections. This intermediate
step can be proved either from a tangent map or directly from a Jacobian. -/
@[expose] def SectionPowers (h : RegularSurface k S) (μ : S ⟶ Y) (g : S ⟶ B)
    (C : SchemeWeilDivisor S) : Prop :=
  ∀ (i : CodimensionOnePoint S) (m : ℕ), C i = m → horizontalDegree (onPrime g i) = 1 →
    (curveGenus k i : ℤ) = weight k i → h.entry i i = 0 → Clear h μ i →
    (∀ j, i ≠ j → 0 < h.entry i j → C j = 0) →
    pullback (prime i).subschemeι (h.line C) = normalLine h i ^ m →
    normalLine h i ^ m = 1 ∨ normalLine h i ^ (m + 1) = 1

omit [IsNormalScheme B] in
theorem TangentAlongSections.powers (tan : TangentAlongSections h μ g C)
    (ext : ∀ i : CodimensionOnePoint S, ExteriorSequence (prime i).subscheme) :
    SectionPowers h μ g C := by
  intro i m _ one gen square clear _ eq
  let _ := curveOver k i
  have := h.prime_curve i
  have t := tan i one gen clear
  rw [eq] at t
  exact normal_bundle (ext i) ((normal_degree h i).trans square) t

/-- The line on the resolution, with each configuration retained separately. -/
@[expose] def RulingExponent (p m d : ℕ) (L : LineBundleClass S) : Prop :=
  (p = 2 ∧ m = 1 ∧ d = 1 ∧ L = 1) ∨
  (p = 2 ∧ m = 1 ∧ d = 2 ∧ L ^ 2 = 1) ∨
  (p = 2 ∧ m = 2 ∧ d = 1 ∧ L ^ 6 = 1) ∨
  (p = 3 ∧ m = 1 ∧ d = 1 ∧ L ^ 2 = 1)

variable [IsModification μ] [IsNoetherian Y]

omit [IsNormalScheme B] in
theorem CanonicalCycle.isolated (c : CanonicalCycle h μ p K C E L)
    (mult : C i = m) (pos : 0 < m) (gen : weight k i ≤ (curveGenus k i : ℤ))
    (amp : ∃ a : LineBundleClass Y, a.IsAmple)
    (coeff : ((p - 1 : ℕ) : ℤ) * m = 2) (A : TotalTransform h μ i)
    (powers : SectionPowers h μ g C) (one : horizontalDegree (onPrime g i) = 1) :
    pullback (prime i).subschemeι L ^ m = 1 ∨
      pullback (prime i).subschemeι L ^ (m + 1) = 1 := by
  obtain ⟨genus, square, clear, disj, normal, eq⟩ := c.double mult pos gen amp coeff A
  rw [eq]
  exact powers i m mult one genus square clear disj normal

theorem CanonicalCycle.component (c : CanonicalCycle h μ p K C E L)
    (base : g ≫ B ↘ Spec (.of k) = S ↘ Spec (.of k))
    (amp : ∃ a : LineBundleClass Y, a.IsAmple) (desc : ∃ M, L = pullback g M)
    (powers : SectionPowers h μ g C)
    (gen : weight k i ≤ (curveGenus k i : ℤ)) (mult : C i = m) (pos : 0 < m)
    (tr : Nonempty (TotalTransform h μ i)) (hd : 0 < horizontalDegree (onPrime g i))
    (conf : Configuration p m (horizontalDegree (onPrime g i))) :
    RulingExponent p m (horizontalDegree (onPrime g i)) L := by
  obtain ⟨A⟩ := tr
  have norm := @section_norm k _ S B _ _ _ _ L i g h base desc (horizontal_dominant hd)
  rcases conf with ⟨rfl, rfl, d⟩ | ⟨rfl, rfl, d⟩ | ⟨rfl, rfl, d⟩
  · have one := c.simple mult pos gen (by decide)
    have killed := norm (n := 1) (by simp [one])
    rcases d with d | d
    · exact .inl ⟨rfl, rfl, d, by simpa [d] using killed⟩
    · exact .inr (.inl ⟨rfl, rfl, d, by simpa [d] using killed⟩)
  · have six : pullback (prime i).subschemeι L ^ 6 = 1 := by
      rcases c.isolated mult pos gen amp (by decide) A powers d with t | t
      · exact pow_multiple t (by decide)
      · exact pow_multiple t (by decide)
    exact .inr (.inr (.inl ⟨rfl, rfl, d, by simpa [d] using norm six⟩))
  · have two : pullback (prime i).subschemeι L ^ 2 = 1 := by
      rcases c.isolated mult pos gen amp (by decide) A powers d with t | t
      · exact pow_multiple t (by decide)
      · exact t
    exact .inr (.inr (.inr ⟨rfl, rfl, d, by simpa [d] using norm two⟩))

theorem CanonicalCycle.ruling (c : CanonicalCycle h μ p K C E L) (hp : 1 < p)
    (base : g ≫ B ↘ Spec (.of k) = S ↘ Spec (.of k))
    (amp : ∃ a : LineBundleClass Y, a.IsAmple) (baseAmp : ∃ a : LineBundleClass B, a.IsAmple)
    (conic : fiberDegree g K = -2) (desc : ∃ M, L = pullback g M)
    (vertical : ∀ j : CodimensionOnePoint S, IsClosed {μ (j : S)} → ¬ IsDominant (onPrime g j))
    (geom : ∀ j, IsDominant (onPrime g j) → weight k j ≤ (curveGenus k j : ℤ) ∧
      Nonempty (TotalTransform h μ j))
    (powers : SectionPowers h μ g C) :
    (p = 2 ∧ L ^ 6 = 1) ∨ (p = 3 ∧ L ^ 2 = 1) := by
  obtain ⟨j, n, mult, pos, hd, conf⟩ := conic_horizontal hp c.strict.effective
    (c.generic_relation base baseAmp conic vertical)
  obtain ⟨gen, tr⟩ := geom j (horizontal_dominant hd)
  have step := c.component base amp desc powers gen mult pos tr hd conf
  rcases step with ⟨e, -, -, t⟩ | ⟨e, -, -, t⟩ | ⟨e, -, -, t⟩ | ⟨e, -, -, t⟩
  · exact .inl ⟨e, by rw [t, one_pow]⟩
  · exact .inl ⟨e, pow_multiple t (by decide)⟩
  · exact .inl ⟨e, t⟩
  · exact .inr ⟨e, t⟩

end Surfaces.Eff
