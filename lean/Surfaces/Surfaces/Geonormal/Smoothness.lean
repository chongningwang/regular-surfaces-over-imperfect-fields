/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.GeometricNormality
public import Surfaces.Geonormal.Crepancy

/-! # The three conclusions of Theorem 8.1 -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {ω : InvertibleSheaf X} {p : ℕ}

open scoped MonoidalCategory

/-- The unique singular point, its full exceptional chain, the K3
resolution and the trivialization on the original surface. -/
def SingularCase (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (ω : InvertibleSheaf X) (p : ℕ) : Prop :=
  (p = 13 ∨ p = 17 ∨ p = 19) ∧
  (∃ (T : MinimalModel k X) (y : Geometric k X), T.Minimal ∧ Singular y ∧
    (∀ z : Geometric k X, Singular z → z = y) ∧ TypeA T y (p - 1) ∧
    IsK3 (AlgebraicClosure k) (T.Y ↘ Spec (.of (AlgebraicClosure k)))) ∧
  Nonempty (ω.obj ≅ 𝟙_ X.Modules)

/-- Theorem 8.1, keeping the implication from geometric normality separate. -/
structure SmoothnessConclusions (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] (ω : InvertibleSheaf X) (p : ℕ) : Prop where
  normal : IsNormalScheme (Geometric k X)
  strong : ∀ y : Geometric k X, StrongFRegular p ((Geometric k X).presheaf.stalk y)
  smooth : 23 ≤ p → Smooth (X ↘ Spec (.of k))
  singular : ¬ Smooth (X ↘ Spec (.of k)) → SingularCase k X ω p

variable [CharP k p]

theorem classificationOfNormal (large : 13 ≤ p) (h : RegularSurface k X)
    (can : IsCanonical k X ω) (deg : TestDegrees k X ω (· = 0))
    (n : GeomNormal k X) (I : SingularityInputs (k := k) ω p) :
    SmoothnessConclusions k X ω p := by
  have prime := CharP.char_is_prime_of_two_le k p (by omega)
  have normal := n _ _ _ (Extend.square k (AlgebraicClosure k) X)
  have := (n.integral h).geometrically_isIntegral _ _ _ (Extend.square k (AlgebraicClosure k) X)
  obtain ⟨T, Ω, c, compare⟩ := crepantResolution I large h can ((numTrivial_mk ω).mpr deg) n
  obtain ⟨D⟩ := I.profile T Ω c
  have singular (bad : ¬ Smooth (X ↘ Spec (.of k))) : SingularCase k X ω p := by
    obtain ⟨primes, ⟨y, sing, chain, unique⟩, k3, trivial⟩ :=
      D.classification h prime large compare bad
    exact ⟨primes, ⟨T, y, c.minimal, sing, unique, chain, k3⟩, mk_eq_one_iff.mp trivial⟩
  refine ⟨normal, D.stronglyRegular, fun bound ↦ ?_, singular⟩
  by_contra bad
  have := (singular bad).1
  omega

/-- Theorem 8.1 conditional on the field, case and singularity inputs. -/
theorem geometricClassification (large : 13 ≤ p)
    (inputs : ∀ [Fact p.Prime], NormalityInputs.{u} p) (h : RegularSurface k X)
    (can : IsCanonical k X ω) (deg : TestDegrees k X ω (· = 0))
    (analysis : GeomNormal k X → SingularityInputs (k := k) ω p) :
    SmoothnessConclusions k X ω p := by
  have n := geometricNormality large inputs h can deg
  exact classificationOfNormal large h can deg n (analysis n)

theorem smoothOfLargeCharacteristic (bound : 23 ≤ p)
    (inputs : ∀ [Fact p.Prime], NormalityInputs.{u} p) (h : RegularSurface k X)
    (can : IsCanonical k X ω) (deg : TestDegrees k X ω (· = 0))
    (analysis : GeomNormal k X → SingularityInputs (k := k) ω p) :
    Smooth (X ↘ Spec (.of k)) :=
  (geometricClassification (by omega) inputs h can deg analysis).smooth bound

end Surfaces.Geonormal
