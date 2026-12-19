/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.GeometricReduction
public import Surfaces.Red.Kummer.ClassGroups.SeparableClasses

/-! # The three inputs to the conditional proof of Theorem 1.2 -/

public section

open AlgebraicGeometry Polynomial

namespace Surfaces.Red

universe u

/-- The numerical finiteness input for the contraction arguments of §§4–5.
Over F = k̄(t), the integral closure of F[u] in every finite separable extension
of F(u) has finite class group modulo squares. -/
abbrev ClassGroupFiniteness (k : Type u) [Field k] : Prop :=
  Kummer.SeparableClasses (FractionRing (AlgebraicClosure k)[X])

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  (p : ℕ) [ExpChar k p]

/-- Additional hypotheses for the regular case of Theorem 1.2. -/
structure MainHypotheses : Prop where
  finiteness : ClassGroupFiniteness k
  resolution : ResolutionHypothesis k X p
  classification : ClassificationHypothesis k X p

end Surfaces.Red
