/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.NumericalResolution

/-! # From intersection identities on a resolution to the graph of §4 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace Surfaces.Red

universe u v

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  {ι : Type v} [Fintype ι]

open RegularSurface

/-- Intersection identities at the exceptional locus over P. The divisors F, V and K
are the general fiber, residual divisor and canonical divisor on Y. The map σ contracts the
exceptional curves. The function multiple sends D to the class of pD on the target. -/
structure Resolution (h : RegularSurface k Y) (p : ℕ) (ι : Type v) [Fintype ι]
    [DecidableEq ι] {Z : Scheme.{u}} (σ : Y ⟶ Z)
    (multiple : SchemeWeilDivisor Z → LineBundleClass Z) where
  e : ι ↪ CodimensionOnePoint Y
  o : ι
  F : SchemeWeilDivisor Y
  V : SchemeWeilDivisor Y
  K : SchemeWeilDivisor Y
  b : ℕ
  a : ι → ℕ
  c : ι → ℕ
  d : ι → ℕ
  m : ι → ℕ
  v : ι → ℕ
  odd : b % 2 = 1
  negative : ∀ i, h.entry (e i) (e i) < 0
  connected : ∀ j, Relation.ReflTransGen (fun i l ↦ i ≠ l ∧
    ((prime (e i)).subschemeι ⁻¹' (prime (e l)).support).Nonempty) o j
  positive : 0 < m o
  moving : ℕ
  rest : ℕ
  generic : (p - 1) * moving + (m o + rest) = 2
  coefficients : ∀ i, m i * p = a i + (p - 1) * (c i + d i)
  sectionF : ∀ i, row h (e i) F = if i = o then (b : ℤ) else 0
  residual : ∀ i, row h (e i) V = v i
  contracted : ∀ i, Contracted σ (e i)
  pullF : ∃ D, h.line (p • F + exceptional e c) = LineBundleClass.pullback σ (multiple D)
  pullV : ∃ D, h.line (p • V + exceptional e d) = LineBundleClass.pullback σ (multiple D)
  pullK : ∃ D, h.line (p • K + exceptional e a) = LineBundleClass.pullback σ (multiple D)
  characteristic : ExpChar k p
  canonicalBundle : ∃ ω : InvertibleSheaf Y,
    IsCanonical k Y ω ∧ h.line K = LineBundleClass.mk ω
  constants : weight k (e o) = 1

namespace Resolution

variable [DecidableEq ι] {h : RegularSurface k Y} {p : ℕ}
  {Z : Scheme.{u}} {σ : Y ⟶ Z} {multiple : SchemeWeilDivisor Z → LineBundleClass Z}
  (R : Resolution h p ι σ multiple)

theorem serre : h.SerreTheory R.K := by
  obtain ⟨ω, can, rep⟩ := R.canonicalBundle
  exact h.serreTheory can rep

theorem orthogonalF (i : ι) : row h (R.e i) (p • R.F + exceptional R.e R.c) = 0 := by
  obtain ⟨_, eq⟩ := R.pullF
  exact (R.contracted i).zero eq

theorem orthogonalV (i : ι) : row h (R.e i) (p • R.V + exceptional R.e R.d) = 0 := by
  obtain ⟨_, eq⟩ := R.pullV
  exact (R.contracted i).zero eq

theorem canonical : row h (R.e R.o) (p • R.K + exceptional R.e R.a) = 0 := by
  obtain ⟨_, eq⟩ := R.pullK
  exact (R.contracted R.o).zero eq

/-- Restrict the three global pullbacks to the exceptional primes over P. -/
abbrev numerical : NumericalResolution h p ι where
  e := R.e
  o := R.o
  F := R.F
  V := R.V
  K := R.K
  b := R.b
  a := R.a
  c := R.c
  d := R.d
  m := R.m
  v := R.v
  negative := R.negative
  connected := R.connected
  positive := R.positive
  coefficients := R.coefficients
  residual := R.residual
  orthogonalF := R.orthogonalF
  orthogonalV := R.orthogonalV
  orthogonalK i := by
    obtain ⟨_, eq⟩ := R.pullK
    exact (R.contracted i).zero eq
  characteristic := R.characteristic
  canonicalBundle := R.canonicalBundle
  odd := R.odd
  moving := R.moving
  rest := R.rest
  generic := R.generic
  sectionF := R.sectionF
  constants := R.constants

/-- Clear denominators in the pullback of the canonical relation. -/
theorem clear :
    p • (R.K + (p - 1) • (R.F + R.V) + exceptional R.e R.m) =
      p • R.K + exceptional R.e R.a + (p - 1) •
        (p • R.F + exceptional R.e R.c + (p • R.V + exceptional R.e R.d)) :=
  R.numerical.clear

/-- Every exceptional curve is orthogonal to the full canonical relation. -/
theorem formula_at (i : ι) :
    row h (R.e i) (R.K + (p - 1) • (R.F + R.V) + exceptional R.e R.m) = 0 :=
  R.numerical.formula_at i

theorem formula :
    row h (R.e R.o) (R.K + (p - 1) • (R.F + R.V) + exceptional R.e R.m) = 0 :=
  R.formula_at R.o

abbrev genus := curveGenus k (R.e R.o)

theorem adj : row h (R.e R.o) R.K + h.entry (R.e R.o) (R.e R.o) =
    2 * (R.genus : ℤ) - 2 :=
  R.numerical.adj

@[expose] def n (i : ι) := (-h.entry (R.e i) (R.e i)).toNat

@[expose] def edge (i j : ι) := (h.entry (R.e i) (R.e j)).toNat

theorem square (i : ι) : h.entry (R.e i) (R.e i) = -(R.n i : ℤ) :=
  R.numerical.square i

theorem incidence (i j : ι) (hne : i ≠ j) :
    0 < R.edge i j ↔ ((prime (R.e i)).subschemeι ⁻¹' (prime (R.e j)).support).Nonempty :=
  R.numerical.incidence i j hne

theorem expand (a : ι → ℕ) (j : ι) :
    row h (R.e j) (exceptional R.e a) =
      (∑ i, a i * R.edge i j : ℕ) - (a j : ℤ) * R.n j :=
  R.numerical.expand a j

theorem cutEq (j : ι) :
    R.c j * R.n j = p * (if j = R.o then R.b else 0) + ∑ i, R.c i * R.edge i j :=
  R.numerical.cutEq j

/-- Compute the same mixed intersection in both orders. -/
theorem mixed (hp : 0 < p) : R.b * R.d R.o = ∑ i, R.c i * R.v i :=
  R.numerical.mixed hp

theorem discrepancyBound :
    p * R.n R.o ≤ 2 * p + R.a R.o * R.n R.o :=
  R.numerical.discrepancyBound

theorem sectionIdentity :
    (R.m R.o - 1) * R.n R.o + 2 =
      2 * R.genus + (p - 1) * (R.b + R.v R.o) + ∑ i, R.m i * R.edge i R.o :=
  R.numerical.sectionIdentity

/-- Pass from the signed intersection equations to the numerical section argument. -/
@[expose] def data (hp : 0 < p) : SectionData p ι :=
  R.numerical.data hp

end Resolution
end Surfaces.Red
