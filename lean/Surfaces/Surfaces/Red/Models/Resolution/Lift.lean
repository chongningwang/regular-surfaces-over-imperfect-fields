/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.Transform

/-! # From the Cartier relation to a signed exceptional divisor on the resolution -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Model

open RegularSurface TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {k : Type u} [Field k] {A : Model k} {Z : Scheme.{u}} {p : ℕ}

/-- Geometry needed to take strict transforms. U is the difference between
the canonical representative on the resolution and the strict transform.
E accounts for the exceptional part of the Cartier pullback of Q. -/
structure Lift (A : Model k) (σ : A.X ⟶ Z) (K M F Q : SchemeWeilDivisor Z)
    (L : LineBundleClass Z) where
  strict : SchemeWeilDivisor Z →ₗ[ℤ] SchemeWeilDivisor A.X
  U : SchemeWeilDivisor A.X
  E : SchemeWeilDivisor A.X
  canonical : A.K = strict K + U
  cartier : A.regular.line (strict Q + E) = LineBundleClass.pullback σ L
  degree : ∀ i : CodimensionOnePoint A.X, let _ := curveOver k i
    intersectionNumber k (prime i).subschemeι (LineBundleClass.pullback σ L) = 0
  mov : ∀ i, 0 ≤ strict M i
  ne : strict M ≠ 0
  avoid : ∀ i, ∃ D : SchemeWeilDivisor A.X, (∀ j, 0 ≤ D j) ∧ D i = 0 ∧
    A.regular.pairing D = A.regular.pairing (strict M)
  fixed : ∀ i, 0 ≤ strict F i
  blocks : ∀ i ∈ (E - U).support, ∃ B : A.Block (E - U) i, ∀ j, strict F (B.e j) = 0

variable {σ : A.X ⟶ Z} {K M F Q : SchemeWeilDivisor Z} {L : LineBundleClass Z}

theorem Lift.correction (T : A.Lift σ K M F Q L)
    (relation : Q = K + (p - 1) • (M + F)) : A.Correction p := by
  have zero : A.regular.pairing (T.strict Q + T.E) = 0 := by
    ext i
    let _ := curveOver k i
    have eq := A.regular.pairing_eq_degree i (T.strict Q + T.E)
    dsimp only at eq
    rw [T.cartier, T.degree] at eq
    exact (A.regular.pairing_comm _ _).trans eq
  let G := T.E - T.U
  let D := (p - 1) • (T.strict M + T.strict F) + G
  have sum : A.K + D = T.strict Q + T.E := by
    have eq := congrArg T.strict relation
    rw [map_add, map_nsmul, map_add] at eq
    rw [eq, T.canonical]
    unfold D G
    abel
  rw [← sum, map_add] at zero
  have eq : A.regular.pairing (-A.K) = A.regular.pairing D := by
    rw [map_neg, neg_eq_iff_add_eq_zero]
    exact zero
  exact Transform.correction ⟨T.strict M, T.strict F, G, T.mov, T.ne, T.avoid, T.fixed,
    T.blocks, eq⟩

end Surfaces.Red.Model
