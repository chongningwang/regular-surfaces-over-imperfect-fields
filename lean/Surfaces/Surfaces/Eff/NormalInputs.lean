/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Discrepancy
public import Surfaces.Eff.Euler
public import Mathlib.AlgebraicGeometry.Birational.Birational

/-! # Geometric inputs for the normal case

All fields in the classification and resolution statements are algebraically
closed. The comparison on a modification asserts equality off the exceptional
locus, expressed as a signed divisor. It has no assertion on its sign, on
crepancy, or on the incidence of the exceptional curves with a ruling.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- Rationality is birationality over the ground field with the affine plane. -/
@[expose] def RationalSurface : Prop :=
  Scheme.BirationalOver (X ↘ Spec (.of k)) (Spec.algebraMap k (MvPolynomial (Fin 2) k))

/-- Over a positive-genus base the general fibers of a birational ruling
remain rational curves of square zero. The base has no rational curves. -/
@[expose] def Ruling (h : RegularSurface k X) : Prop :=
  ∃ (B : Scheme.{u}) (β : B ⟶ Spec (.of k)) (f : X ⟶ B),
    NoRationalCurves β ∧ f ≫ β = X ↘ Spec (.of k) ∧
    Set.Infinite {b : B | ∃ i : CodimensionOnePoint X,
      curveGenus k i = 0 ∧ h.entry i i = 0 ∧ ∀ x ∈ (prime i).support, f x = b}

variable (K : Type u) [Field K]

/-- Surface resolution of singularities with projective source. -/
@[expose] def ResolutionExists [IsAlgClosed K] : Prop :=
  ∀ {Z : Scheme.{u}} [IsNormalScheme Z] [IsIntegral Z] (β : Z ⟶ Spec (.of K))
    [IsProper β], topologicalKrullDim Z = 2 →
      (∃ a : LineBundleClass Z, a.IsAmple) → Nonempty (Desingularization β)

/-- Existence of the dualizing line bundle in the regular case. -/
@[expose] def CanonicalExists (k : Type u) [Field k] : Prop :=
  ∀ {S : Scheme.{u}} [S.Over (Spec (.of k))], RegularSurface k S →
    ∃ ω : InvertibleSheaf S, IsCanonical k S ω

/-- Formation of the dualizing sheaf commutes with a scalar extension. -/
@[expose] def CanonicalBaseChange [Algebra k K] : Prop :=
  ∀ {X : Scheme.{u}} [X.Over (Spec (.of k))], RegularSurface k X →
    ∀ ω : InvertibleSheaf X, IsCanonical k X ω →
      let _ := Extend.over k K X
      IsCanonical K (Extend k K X) ((InvertibleSheaf.pullback (Extend.fst k K X)).obj ω)

/-- Restriction of canonical bundles to the isomorphism locus of a
modification over a normal surface and the divisor localization sequence. -/
@[expose] def CanonicalRestriction : Prop :=
  ∀ {Z : Scheme.{u}} [Z.Over (Spec (.of K))] [IsNormalScheme Z] [IsIntegral Z]
    [IsProper (Z ↘ Spec (.of K))] (A : Desingularization (Z ↘ Spec (.of K)))
    (η : InvertibleSheaf Z) (ω : InvertibleSheaf A.Y), IsCanonical K Z η →
    IsCanonical K A.Y ω → ∃ E : SchemeWeilDivisor A.Y, Exceptional.Supported A.σ E ∧
      mk ω * A.regular.line E = pullback A.σ (mk η)

/-- The ruled-surface part of the smooth projective classification. -/
@[expose] def RuledClassification [IsAlgClosed K] : Prop :=
  ∀ {S : Scheme.{u}} [S.Over (Spec (.of K))] (h : RegularSurface K S)
    (ω : InvertibleSheaf S) (D H : SchemeWeilDivisor S), IsCanonical K S ω →
    h.line D = mk ω → (h.line H).IsAmple → h.pairing D H < 0 →
    RationalSurface K S ∨ Ruling K S h

/-- The exponent from smooth projective surface classification (Bombieri–Mumford). -/
@[expose] def SmoothClassification [IsAlgClosed K] : Prop :=
  ∀ {S : Scheme.{u}} [S.Over (Spec (.of K))], RegularSurface K S →
    ∀ ω : InvertibleSheaf S, IsCanonical K S ω → NumTrivial K S (mk ω) → mk ω ^ 12 = 1

/-- Birational invariance of the structure-sheaf Euler characteristic
on smooth surfaces, specialized to the plane. -/
@[expose] def RationalEuler [IsAlgClosed K] : Prop :=
  ∀ {S : Scheme.{u}} [S.Over (Spec (.of K))], RegularSurface K S →
    RationalSurface K S → chi K (1 : LineBundleClass S) = 1

/-- Noether's formula, Poincaré duality and the identification of the
first Betti number with twice the Albanese dimension. -/
@[expose] def NoetherFormula [IsAlgClosed K] : Prop :=
  ∀ {S : Scheme.{u}} [S.Over (Spec (.of K))] (h : RegularSurface K S)
    (ω : InvertibleSheaf S) (D : SchemeWeilDivisor S), IsCanonical K S ω →
    h.line D = mk ω → TrivialAlbanese K S → ∃ b₂ : ℕ,
      12 * chi K (1 : LineBundleClass S) = h.pairing D D + 2 + b₂

end Surfaces.Eff
