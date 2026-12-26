/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.GeneralPair
public import Surfaces.Geonormal.MinimalPresentation

/-! # Local genus estimates for the noncrepant branch of Corollary 8.5 -/

public section
noncomputable section

universe u

namespace Surfaces.Geonormal

open IsLocalRing Taylor

/-- In codimension at least two, a Koszul pair supplies the genus estimate
used by Corollary 8.5. -/
def LocalEstimate.ofKoszul {K R : Type u} [Field K] [CommRing R] [Algebra K R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    {c p g : ℕ} [CharP K p] (hp : p.Prime) (large : 7 ≤ p) (hc : 2 ≤ c)
    (res : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (π : KaehlerDifferential K R →ₗ[R] R) (surj : Function.Surjective π)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = c + 2)
    (ci : CompleteIntersection K R c)
    (geom : ∀ s : Slice K R (Fin (c + 1)) (2 * (p / 6)),
      s.J.radical = maximalIdeal R → HasKoszulPair K s.J c g) :
    LocalEstimate K R p g where
  algebra := inferInstance
  residue := res
  projection := π
  surjective := surj
  lower D t ht hit := by
    obtain ⟨_, _, _, _, _, _, bound⟩ := genus_comparison hp large D res ht hit dim emb ci geom
    have := bound (Or.inl hc)
    omega

/-- At a hypersurface with the type A alternative excluded, the binary reduction
provides the estimate used by Corollary 8.5. -/
def LocalEstimate.ofHypersurface {K R : Type u} [Field K] [IsAlgClosed K] [CommRing R]
    [Algebra K R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [IsDomain (Hat R)]
    {p g : ℕ} [CharP K p] (hp : p.Prime) (large : 7 ≤ p)
    (res : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (π : KaehlerDifferential K R →ₗ[R] R) (surj : Function.Surjective π)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = 1 + 2)
    (ci : CompleteIntersection K R 1) (geom : Binary.Geometry K R (p / 6) g)
    (exclude : ¬ HasTypeACompletion K R) : LocalEstimate K R p g where
  algebra := inferInstance
  residue := res
  projection := π
  surjective := surj
  lower D t ht hit :=
    (local_genus hp large le_rfl D res ht hit dim emb ci (fun _ ↦ geom)
      (fun h ↦ by omega)).resolve_left exclude

/-- The non-type-A estimate in all positive codimensions from surface principalizations. -/
def LocalEstimate.ofPrincipalizations {K R : Type u} [Field K] [IsAlgClosed K] [CommRing R]
    [Algebra K R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [IsDomain (Hat R)]
    {c p g : ℕ} [CharP K p] (hp : p.Prime) (large : 7 ≤ p) (hc : 1 ≤ c)
    (res : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (π : KaehlerDifferential K R →ₗ[R] R) (surj : Function.Surjective π)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = c + 2)
    (ci : CompleteIntersection K R c)
    (resolve : SurfacePrincipalizations K R c (2 * (p / 6)) g)
    (exclude : ¬ HasTypeACompletion K R) : LocalEstimate K R p g where
  algebra := inferInstance
  residue := res
  projection := π
  surjective := surj
  lower D t ht hit :=
    (local_genus_of_principalizations hp large hc D (z := t) res ht hit dim emb ci
      resolve).resolve_left exclude

section OnePresentation

variable {K R : Type u} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  {c p g : ℕ} [CharP K p]

/-- The local dichotomy of Theorem 8.3 using one minimal presentation. -/
theorem Taylor.local_genus_of_one_presentation (hp : p.Prime) (large : 7 ≤ p) (hc : 1 ≤ c)
    (D : Derivation K R R) {z : R}
    (res : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (ht : z ∈ maximalIdeal R) (hit : D z = 1)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = c + 2)
    (ci : OnePresentation K R c) (resolve : SurfacePrincipalizations K R c (2 * (p / 6)) g)
    (regular : IsDomain (Hat R) ∨ PuncturedDifferentialBound K R := by exact Or.inl inferInstance) :
    HasTypeACompletion K R ∨ p / 6 ≤ g :=
  local_genus_of_principalizations hp large hc D res ht hit dim emb
    (ci.completeIntersection emb) resolve regular

/-- The corresponding non-type-A input to Corollary 8.5. -/
def LocalEstimate.ofOnePresentation [IsDomain (Hat R)] (hp : p.Prime) (large : 7 ≤ p) (hc : 1 ≤ c)
    (res : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (π : KaehlerDifferential K R →ₗ[R] R) (surj : Function.Surjective π)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = c + 2)
    (ci : OnePresentation K R c) (resolve : SurfacePrincipalizations K R c (2 * (p / 6)) g)
    (exclude : ¬ HasTypeACompletion K R) : LocalEstimate K R p g :=
  LocalEstimate.ofPrincipalizations hp large hc res π surj dim emb
    (ci.completeIntersection emb) resolve exclude

end OnePresentation

end Surfaces.Geonormal
