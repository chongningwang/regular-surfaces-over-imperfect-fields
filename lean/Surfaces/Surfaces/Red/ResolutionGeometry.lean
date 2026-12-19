/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Global
public import Surfaces.Red.Canonical.Moving
public import Surfaces.Red.Models.Resolution.Horizontal
public import Surfaces.Red.Models.Resolution.Strict

/-! # Separate geometric inputs to the numerically trivial branch

The three resolution inputs concern the surface and its linear systems.
The four ruling inputs concern regular models and their maps to curves.
None takes a failure of geometric reducedness as a premise.
-/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface Canonical Modification TauCeti.AlgebraicGeometry.LineBundleClass

universe u

/-- Resolve normalized finite height-one changes over their fields of constants.
This includes the identity extension and makes no assumption on the canonical class. -/
@[expose] def ResolutionExistence (k : Type u) [Field k] (p : ℕ) [ExpChar k p] : Prop :=
  ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))] (h : RegularSurface k X)
    (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K],
    Frobenius.HeightOne p (algebraMap k K) →
    let N := h.normalizedChange K (Spec.algebraMap k K)
    ∃ (l : Type u) (_ : Field l) (base : N.Y ⟶ Spec (.of l)),
      Nonempty (Desingularization base)

/-- A canonical Weil divisor on a normal surface admits a canonical representative
upstairs agreeing at all strict primes, allowing the field of constants to change. -/
@[expose] def CanonicalComparison (l : Type u) [Field l] : Prop :=
  ∀ {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    [∀ t : CodimensionOnePoint Z, IsDiscreteValuationRing (Z.presheaf.stalk (t : Z))]
    {base : Z ⟶ Spec (.of l)} (A : Desingularization base), A.Minimal →
    ∀ (K : Type u) [Field K] [Z.Over (Spec (.of K))] [IsProper (Z ↘ Spec (.of K))]
      (D : SchemeWeilDivisor Z), TopDual K Z D.sheaf →
    let _ := A.regular.integral
    ∃ (P : SchemeWeilDivisor A.Y) (ω : InvertibleSheaf A.Y),
      IsCanonical l A.Y ω ∧ A.regular.line P = LineBundleClass.mk ω ∧
      ∀ j, P (strictPrime A.σ j) = D j

/-- Choose a moving member on the target. For each of its primes, a member
missing that prime agrees numerically upstairs after effective exceptional correction. -/
@[expose] def MovingComparison (l : Type u) [Field l] : Prop :=
  ∀ {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    {base : Z ⟶ Spec (.of l)} (A : Desingularization base), A.Minimal →
    ∀ (M : SchemeWeilDivisor Z), Movable M →
    let _ := A.regular.integral
    ∃ M' ∈ (orders Z).completeLinearSystem M, ∀ i ∈ M'.support,
      ∃ H ∈ (orders Z).completeLinearSystem M, H i = 0 ∧
      ∃ E : SchemeWeilDivisor A.Y, 0 ≤ E ∧ (∀ j, E (strictPrime A.σ j) = 0) ∧
        A.regular.pairing (strict A.σ H + E) = A.regular.pairing (strict A.σ M')

/-- Common domain of the two ruling hypotheses. The Cartier index bound is
available on the target in both formulations. -/
@[expose] def RulingLaw (l : Type u) [Field l] (p : ℕ)
    (result : ∀ {Y B : Model l} {Z : Scheme.{u}}, Model.CurveRuling Y B → (Y.X ⟶ Z) →
      (SchemeWeilDivisor Z → LineBundleClass Z) → Prop) : Prop :=
  ∀ {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    [∀ t : CodimensionOnePoint Z, IsDiscreteValuationRing (Z.presheaf.stalk (t : Z))]
    {base : Z ⟶ Spec (.of l)} (A : Desingularization base), A.Minimal →
    ∀ (P : SchemeWeilDivisor A.Y) (ω : InvertibleSheaf A.Y)
      (can : IsCanonical l A.Y ω) (rep : A.regular.line P = LineBundleClass.mk ω),
    let _ := A.regular.integral
    let Y : Model l := ⟨A.Y, A.over, A.regular, P, A.regular.serreTheory can rep⟩
    ∀ (B : Model l), Y.Reaches B → B.Terminal → ∀ (r : Model.CurveRuling Y B)
      (cartier : ∀ E : SchemeWeilDivisor Z, ∃! C : Scheme.CartierDivisor Z,
        C.toWeilDivisor = p • E)
      (D M F : SchemeWeilDivisor Z) (Q : Scheme.CartierDivisor Z),
      (∀ j, P (strictPrime A.σ j) = D j) → Movable M → M ≠ 0 → Fixed (M + F) F →
      Q.toWeilDivisor = D + (p - 1) • (M + F) →
      (∀ i, let _ := curveOver l (Y := A.Y) i
        intersectionNumber l (prime i).subschemeι (LineBundleClass.pullback A.σ Q.toLineBundleClass)
          = 0) →
      result r A.σ (fun E ↦ (cartier E).exists.choose.toLineBundleClass)

/-- The horizontal section and the cleared pullback coefficients in §4.
The surface Z need not come from a field extension. These are hypotheses on a
Cartier relation on Z, with zero degree on every curve of its resolution. -/
@[expose] def HorizontalSections (l : Type u) [Field l] (p : ℕ) : Prop :=
  RulingLaw l p fun {Y _ _} r σ m ↦
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (R : Resolution Y.regular p ι σ m),
      Nonempty (RuledSection r R)

/-- The local intersection version of the ruling hypothesis. The result has no
dependence on the map assigning line bundles to Cartier multiples. -/
@[expose] def HorizontalIntersections (l : Type u) [Field l] (p : ℕ) : Prop :=
  RulingLaw l p fun {Y _ _} r σ _ ↦
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (R : ExceptionalData Y.regular p ι),
      Nonempty (RulingIntersections r σ R)

/-- Sufficient geometric inputs. The laws over the resolution field are
needed only over infinite fields of finite degree over the ground field. -/
structure ResolutionGeometry (k : Type u) [Field k] (p : ℕ) [ExpChar k p] : Prop where
  existence : ResolutionExistence k p
  canonical : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    CanonicalComparison l
  moving : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    MovingComparison l
  terminal : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    TerminalRulings l p
  sectionData : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    HorizontalSections l p
  supports : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    RuledSupports l
  fibers : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    RuledFibers l

/-- The same six other geometric inputs with local intersections in the curve case. -/
structure IntersectionGeometry (k : Type u) [Field k] (p : ℕ) [ExpChar k p] : Prop where
  existence : ResolutionExistence k p
  canonical : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    CanonicalComparison l
  moving : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    MovingComparison l
  terminal : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    TerminalRulings l p
  sectionData : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    HorizontalIntersections l p
  supports : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    RuledSupports l
  fibers : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
    RuledFibers l

end Surfaces.Red
