/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Normality.Scheme
public import Surfaces.Eff.WitnessFormula
public import Surfaces.Eff.FiniteNonnormal

/-! # Detecting failure of geometric normality over a finite height-one extension

Apply descent of the normalization in the reduced case and finite
detection of nilpotents otherwise.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ}

/-- The classical geometric normality criterion for a finite type scheme over a
field of positive characteristic. See Tanaka, Invariants, Proposition 2.10(3). -/
@[expose] def RootNormality (k : Type u) [Field k] (p : ℕ) [ExpChar k p] : Prop :=
  1 < p → ∀ {Z : Scheme.{u}} (x : Z ⟶ Spec (.of k))
    [LocallyOfFiniteType x] [QuasiCompact x],
    IsNormalScheme (pullback x (frobeniusBase k p)) → geometrically IsNormalScheme x

/-- The general criterion specializes to the original finite-type statement. -/
theorem rootNormality (k : Type u) [Field k] (p : ℕ) [ExpChar k p] : RootNormality k p :=
  fun hp _ f _ _ ↦ Normality.rootNormality hp f

theorem exists_witness [ExpChar k p] (hp : 1 < p)
    (h : RegularSurface k X) (nn : ¬ GeomNormal k X) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K), Witness h p K := by
  have := h.integral
  by_cases red : GeometricallyReduced (X ↘ Spec (.of k))
  · have := h.proper
    let _ : Algebra k k := (frobenius k p).toAlgebra
    have := Extend.irreducible k h
    have := pullback_of_geometrically red.geometrically_isReduced k (Spec.algebraMap k k)
    have bad : ¬ IsNormalScheme (Extend k k X) := fun n ↦ nn (rootNormality k p hp _ n)
    have ht : Frobenius.HeightOne p (algebraMap k k) := fun z ↦ ⟨z, rfl⟩
    obtain ⟨F, field, alg, fin, base, -, bad⟩ := finite_nonnormal_change (by omega : 0 < p)
      ht (isIntegral_of_irreducibleSpace_of_isReduced _) bad
    exact ⟨F, field, alg, fin, base, fun _ ↦ bad, fun no ↦ (no red).elim⟩
  obtain ⟨F, field, alg, fin, base, bad⟩ := Canonical.finite_obstruction hp red
  exact ⟨F, field, alg, fin, base, fun yes ↦ (red yes).elim, fun _ ↦ bad⟩

end Surfaces.Eff
