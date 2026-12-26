/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ResolutionComparison

/-! # The local geometric genus computed on a resolution -/

public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace Surfaces.Geonormal.Taylor

universe u

/-- The resolution definition of geometric genus for a local surface at a rational
closed point. The existence proof does not specify a preferred resolution. -/
def localGeometricGenus (K : Type u) [Field K] {R : Type u} [CommRing R] [IsLocalRing R]
    [Algebra K R] (resolve : Nonempty (ReferenceResolution R)) : ℕ :=
  (Classical.choice resolve).h1Dim K

/-- Every resolution computes the same geometric genus. -/
theorem localGeometricGenus_eq (K : Type u) [Field K] {R : Type u} [CommRing R]
    [IsLocalRing R] [IsDomain R] [IsNoetherianRing R] [Algebra K R]
    (resolve : Nonempty (ReferenceResolution R)) (dim : ringKrullDim R = 2)
    (M : ReferenceResolution R) : localGeometricGenus K resolve = M.h1Dim K :=
  ReferenceResolution.h1Dim_eq K (Classical.choice resolve) M dim

variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [LocallyOfFiniteType (X ↘ Spec (.of K))] {x : X}

/-- Theorem 8.3 given a minimal complete intersection presentation and existence
of a resolution which is an isomorphism over the puncture. -/
theorem local_geometric_genus_bound [IsNormalScheme X] [IsAlgClosed K] [IsIntegral X]
    {p : ℕ} [CharP K p]
    (large : 7 ≤ p) (dim : topologicalKrullDim X = 2)
    (closed : IsClosed ({x} : Set X)) (sing : ¬ IsRegularLocalRing (X.presheaf.stalk x))
    (D : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x))
    {t : X.presheaf.stalk x} (ht : t ∈ maximalIdeal _) (hit : D t = 1)
    (ci : OnePresentation K (X.presheaf.stalk x)
      ((maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2))
    (resolve : Nonempty (ReferenceResolution (X.presheaf.stalk x))) :
    HasTypeACompletion K (X.presheaf.stalk x) ∨ p / 6 ≤ localGeometricGenus K resolve := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  obtain ⟨M⟩ := resolve
  rw [localGeometricGenus_eq K _ (surface_stalk_dim K dim closed) M]
  exact genus_on_resolution K large dim closed sing D ht hit ci M

end Surfaces.Geonormal.Taylor
