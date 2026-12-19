/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Picard
public import Surfaces.Eff.OrderExample

/-! # What it means for a uniform exponent to be optimal

A valid exponent works for every field and surface in its stated range.
Divisibility characterizes *all* valid exponents, including zero. The
least positive one is then immediate. No individual example is required
to realize a least common multiple.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {p m n : ℕ}

/-- Uniformity with an optional restriction on the characteristic.
The surface need not have exact constants. -/
@[expose] def CanonicalExponent (range : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [CharP k p], range p →
    ∀ {X : Scheme.{u}} [X.Over (Spec (.of k))], ProjectiveSurface k X →
      ∀ {ω : InvertibleSheaf X}, IsCanonical k X ω → NumTrivial k X (mk ω) → mk ω ^ n = 1

/-- The separate case B bound in characteristic `p`. -/
@[expose] def CaseBExponent (p n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] {X : Scheme.{u}} [X.Over (Spec (.of k))],
    RegularSurface k X → ∀ {ω : InvertibleSheaf X}, IsCanonical k X ω →
      NumTrivial k X (mk ω) → ¬ GeomNormal k X → ¬ TrivialAlbanese k X → mk ω ^ n = 1

/-- The bound on all numerically trivial lines for trivial Albanese. -/
@[expose] def PicardExponent (n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))],
    RegularSurface k X → ∀ {ω : InvertibleSheaf X}, IsCanonical k X ω →
      NumTrivial k X (mk ω) → TrivialAlbanese k X →
        ∀ L : LineBundleClass X, NumTrivial k X L → L ^ n = 1

@[expose] def ExampleB (p n : ℕ) : Prop :=
  ∃ (k : Type u) (_ : Field k) (_ : CharP k p) (X : Scheme.{u}) (_ : X.Over (Spec (.of k)))
    (ω : InvertibleSheaf X), RegularSurface k X ∧ IsCanonical k X ω ∧ NumTrivial k X (mk ω) ∧
      ¬ GeomNormal k X ∧ ¬ TrivialAlbanese k X ∧ orderOf (mk ω) = n

@[expose] def PicardExample (p n : ℕ) : Prop :=
  ∃ (k : Type u) (_ : Field k) (_ : CharP k p) (X : Scheme.{u}) (_ : X.Over (Spec (.of k)))
    (ω : InvertibleSheaf X) (L : LineBundleClass X),
    RegularSurface k X ∧ IsCanonical k X ω ∧ NumTrivial k X (mk ω) ∧
      TrivialAlbanese k X ∧ NumTrivial k X L ∧ orderOf L = n

theorem ExampleC.picard {k : Type u} [Field k] [CharP k p] (e : ExampleC k n) :
    PicardExample.{u} p n := by
  obtain ⟨X, o, ω, h, c, t, -, a, eq⟩ := e
  exact ⟨k, inferInstance, inferInstance, X, o, ω, mk ω, h, c, t, a, t, eq⟩

theorem ExampleC.canonical {k : Type u} [Field k] [CharP k p] (e : ExampleC k n)
    {range : ℕ → Prop} (r : range p) (h : CanonicalExponent.{u} range m) : n ∣ m := by
  obtain ⟨X, _, ω, s, c, t, -, -, rfl⟩ := e
  exact orderOf_dvd_of_pow_eq_one (h k p r (projective s) c t)

theorem ExampleB.canonical (e : ExampleB.{u} p n)
    {range : ℕ → Prop} (r : range p) (h : CanonicalExponent.{u} range m) : n ∣ m := by
  obtain ⟨k, _, _, X, _, ω, s, c, t, -, -, rfl⟩ := e
  exact orderOf_dvd_of_pow_eq_one (h k p r (projective s) c t)

theorem ExampleB.lower (e : ExampleB.{u} p n) (h : CaseBExponent.{u} p m) : n ∣ m := by
  obtain ⟨k, _, _, X, _, ω, s, c, t, nn, nt, rfl⟩ := e
  exact orderOf_dvd_of_pow_eq_one (h k s c t nn nt)

theorem PicardExample.lower (e : PicardExample.{u} p n) (h : PicardExponent.{u} m) : n ∣ m := by
  obtain ⟨k, _, _, X, _, ω, L, s, c, t, a, l, rfl⟩ := e
  exact orderOf_dvd_of_pow_eq_one (h k s c t a L l)

/-- For the uniform upper bounds we use the main inputs for each positive
characteristic and the smooth inputs in characteristic zero. -/
structure UniformInputs : Prop where
  pos : ∀ p : ℕ, ∀ [Fact p.Prime], MainInputs.{u} p
  zero : ∀ k : Type u, ∀ [Field k] [CharZero k],
    CanonicalBaseChange k (AlgebraicClosure k) ∧ SmoothClassification (AlgebraicClosure k)

theorem UniformInputs.canonical (th : UniformInputs.{u}) :
    CanonicalExponent.{u} (fun _ ↦ True) 60 ∧ CanonicalExponent.{u} (· ≠ 5) 12 := by
  have bound (k : Type u) [Field k] (p : ℕ) [CharP k p]
      {X : Scheme.{u}} [X.Over (Spec (.of k))] : UniformBound k X p := by
    refine uniform_bound (k := k) (X := X) (p := p) (fun [_] ↦ th.pos p) ?_
    intro hp F _ _ _
    have : CharP F 0 := hp ▸ charP_of_injective_ringHom (algebraMap k F).injective p
    have := CharP.charP_to_charZero F
    exact th.zero F
  exact ⟨fun k _ p _ _ _ _ h ω c t ↦ (bound k p h ω c ((numTrivial_mk _).mp t)).1,
    fun k _ p _ hp _ _ h ω c t ↦ (bound k p h ω c ((numTrivial_mk _).mp t)).2 hp⟩

theorem CanonicalExponent.multiple {range : ℕ → Prop}
    (h : CanonicalExponent.{u} range m) (d : m ∣ n) : CanonicalExponent.{u} range n :=
  fun k _ p _ hp _ _ s _ c t ↦ pow_multiple (h k p hp s c t) d

theorem PicardExponent.multiple (h : PicardExponent.{u} m) (d : m ∣ n) :
    PicardExponent.{u} n :=
  fun k _ _ _ s _ c t a L l ↦ pow_multiple (h k s c t a L l) d

theorem CaseBExponent.multiple (h : CaseBExponent.{u} p m) (d : m ∣ n) :
    CaseBExponent.{u} p n :=
  fun k _ _ _ _ s _ c t nn nt ↦ pow_multiple (h k s c t nn nt) d

theorem UniformInputs.picard (th : UniformInputs.{u})
    (formula : ∀ k : Type u, ∀ [Field k], NoetherFormula (AlgebraicClosure k))
    (change : ∀ k : Type u, ∀ [Field k], AlbaneseChange k (AlgebraicClosure k)) :
    PicardExponent.{u} 30 := by
  intro k _ X _ h ω c t a L l
  have z : ringChar k = 0 → CanonicalBaseChange k (AlgebraicClosure k) := by
    intro e
    have : CharP k 0 := e ▸ ringChar.charP k
    have := CharP.charP_to_charZero k
    exact @(th.zero k).1
  exact (picard_bound (p := ringChar k) (fun [_] ↦ th.pos (ringChar k)) z
    (formula k) (change k) h ω c
    ((numTrivial_mk ω).mp t) a L l).2

end Surfaces.Eff
