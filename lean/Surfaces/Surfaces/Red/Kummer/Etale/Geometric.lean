/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Etale.Classes
public import Surfaces.Red.Models.Bounds.NumericalFiniteness

/-! # Applying the étale Kummer sequence to the geometric normalization -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {p : ℕ} [CharP k p]

/-- The characteristic bound makes the Kummer square map étale locally surjective. -/
theorem Kummer.two_isUnit {S : Scheme.{u}} (f : S ⟶ Spec (.of k)) (hp : 2 < p) :
    IsUnit (2 : Γ(S, ⊤)) := by
  have hn : ((2 : ℕ) : k) ≠ 0 := by
    intro eq
    have := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff k p _).mp eq) hp
    contradiction
  let φ : k →+* Γ(S, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
  rw [← Nat.cast_ofNat (R := Γ(S, ⊤)) (n := 2), ← map_natCast φ]
  exact (isUnit_iff_ne_zero.mpr hn).map φ

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Only the comparison and finiteness on the single normalized change are required. -/
theorem RegularSurface.geometric_squares_of_kummer (h : RegularSurface k X) (hp : 2 < p)
    (compare : Kummer.PicardComparison
      (h.normalizedChange (AlgebraicClosure k) (Spec.algebraMap k (AlgebraicClosure k))).Y)
    (fin : Finite (Kummer.H2
      (h.normalizedChange (AlgebraicClosure k) (Spec.algebraMap k (AlgebraicClosure k))).Y)) :
    GeometricSquares h := by
  let K := AlgebraicClosure k
  let g := Spec.algebraMap k K
  let N := h.normalizedChange K g
  let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) g ≫ (X ↘ Spec (.of k))
  exact Kummer.finite_squares N.Y (Kummer.two_isUnit f hp) compare fin

/-- Produces the finiteness input of `regularCase_of_geometric_squares` from étale
cohomology on normal integral proper schemes over the algebraic closure. -/
theorem geometric_squares_of_etale
    (compare : ∀ (S : Scheme.{u}) [IsIntegral S] [IsNormalScheme S]
      (f : S ⟶ Spec (.of (AlgebraicClosure k))) [IsProper f],
      Nonempty (Kummer.PicardComparison S))
    (fin : ∀ (S : Scheme.{u}) [IsIntegral S] [IsNormalScheme S]
      (f : S ⟶ Spec (.of (AlgebraicClosure k))) [IsProper f],
      IsUnit (2 : Γ(S, ⊤)) → Finite (Kummer.H2 S)) :
    7 ≤ p → ∀ h : RegularSurface k X, GeometricSquares h := by
  intro hp h
  let K := AlgebraicClosure k
  let g := Spec.algebraMap k K
  let N := h.normalizedChange K g
  have := N.normal
  have := N.integral
  have := N.proper
  let f := N.π ≫ pullback.snd (X ↘ Spec (.of k)) g
  obtain ⟨e⟩ := compare N.Y f
  have two := Kummer.two_isUnit (N.π ≫ pullback.fst (X ↘ Spec (.of k)) g ≫
    (X ↘ Spec (.of k))) (show 2 < p by omega)
  exact h.geometric_squares_of_kummer (show 2 < p by omega) e (fin N.Y f two)

end Surfaces.Red
