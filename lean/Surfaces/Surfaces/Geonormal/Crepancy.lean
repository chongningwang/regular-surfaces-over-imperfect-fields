/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.SurfaceClassification
public import Surfaces.Geonormal.SurfacePoint
public import Surfaces.Eff.NormalResolution
public import Surfaces.Eff.CanonicalUnique
import all Surfaces.Geonormal.SurfaceClassification

/-! # Resolving the geometric surface and excluding positive local genus -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {ω : InvertibleSheaf X} {p : ℕ}

/-- The comparison produced by the minimal resolution in Lemma 8.2. -/
structure Correction (ω : InvertibleSheaf X) (T : MinimalModel k X)
    (Ω : InvertibleSheaf T.Y) (Z : SchemeWeilDivisor T.Y) : Prop where
  minimal : T.Minimal
  canonical : IsCanonical (AlgebraicClosure k) T.Y Ω
  supported : Exceptional.Supported T.σ Z
  effective : ∀ i, 0 ≤ Z i
  formula : mk Ω * T.regular.line Z =
    pullback T.σ (pullback (Extend.fst k (AlgebraicClosure k) X) (mk ω))

/-- This part of 8.2 only requires geometric normality, independently of 7.6. -/
theorem resolutionAlternative (input : ResolutionInputs k (AlgebraicClosure k))
    (ruled : RuledClassification (AlgebraicClosure k))
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (n : GeomNormal k X) :
    ∃ T : MinimalModel k X, ∃ Ω Z, Correction ω T Ω Z ∧
      (RationalSurface (AlgebraicClosure k) T.Y ∨ Z = 0) := by
  let K := AlgebraicClosure k
  let _ := Extend.over k K X
  have := n _ _ _ (Extend.square k K X)
  have := (n.integral h).geometrically_isIntegral _ _ _ (Extend.square k K X)
  have := Extend.proper K h
  have := isNoetherian_of_finiteType (Extend.base k K X)
  obtain ⟨A, Ω, Z, m, factors, c, supp, eq⟩ := normal_resolution input h n can
  have amp := Extend.ample K h
  have eff := correction_effective amp m c supp eq
  exact ⟨A, Ω, Z, ⟨m, c, supp, eff, eq⟩,
    rational_or_crepant amp ruled m factors c supp eq (on_resolution h A num)⟩

/-- Local genera in the noncrepant rational case. The total estimate comes
from Leray and duality. The local estimate of 8.3 enters separately. -/
structure LocalGenera {V : Scheme.{u}} (pg : V → ℕ) where
  points : Finset V
  singular : ∀ y ∈ points, Singular y
  positive : ∃ y ∈ points, 0 < pg y
  total : ∑ y ∈ points, pg y ≤ 1

theorem LocalGenera.unique {V : Scheme.{u}} {pg : V → ℕ} (G : LocalGenera pg) :
    ∃ y ∈ G.points, pg y = 1 ∧ ∀ z ∈ G.points, 0 < pg z → z = y := by
  classical
  obtain ⟨y, hy, pos⟩ := G.positive
  have le := (Finset.single_le_sum (f := pg) (fun _ _ ↦ Nat.zero_le _) hy).trans G.total
  refine ⟨y, hy, by omega, fun z hz high ↦ ?_⟩
  by_contra ne
  have sub : {z, y} ⊆ G.points := Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hy)
  have pair := (Finset.sum_le_sum_of_subset (f := pg) sub).trans G.total
  rw [Finset.sum_insert (by simpa using ne), Finset.sum_singleton] at pair
  omega

theorem LocalGenera.impossible {V : Scheme.{u}} {pg : V → ℕ} (G : LocalGenera pg)
    (large : 13 ≤ p) (lower : ∀ y, Singular y → 0 < pg y → p / 6 ≤ pg y) : False := by
  obtain ⟨y, hy, one, -⟩ := G.unique
  have := lower y (G.singular y hy) (by omega)
  omega

/-- Remaining inputs from surface classification, local cohomology and
the identification of the dualizing line on a smooth surface. -/
structure SingularityInputs (ω : InvertibleSheaf X) (p : ℕ) where
  resolution : ResolutionInputs k (AlgebraicClosure k)
  ruled : RuledClassification (AlgebraicClosure k)
  genus : MinimalModel k X → Geometric k X → ℕ
  genera : ∀ (T : MinimalModel k X) Ω Z, Correction ω T Ω Z →
    RationalSurface (AlgebraicClosure k) T.Y → Z ≠ 0 → Nonempty (LocalGenera (genus T))
  localEstimate : ∀ (T : MinimalModel k X), T.Minimal → ∀ y, Singular y →
    0 < genus T y → LocalEstimate (AlgebraicClosure k) ((Geometric k X).presheaf.stalk y)
      p (genus T y)
  profile : ∀ (T : MinimalModel k X) Ω, Correction ω T Ω 0 → Nonempty (ResolutionProfile p T)
  duality : ∀ (T : MinimalModel k X)
    (_sm : SmoothOfRelativeDimension 2 (T.Y ↘ Spec (.of (AlgebraicClosure k)))),
    let _ := SmoothOfRelativeDimension.smooth 2 (T.Y ↘ Spec (.of (AlgebraicClosure k)))
    IsCanonical (AlgebraicClosure k) T.Y
      (FiniteLocallyFreeSheaf.det
        (FiniteLocallyFreeSheaf.relativeDifferentials (AlgebraicClosure k) T.Y))

theorem crepantResolution (I : SingularityInputs (k := k) ω p) (large : 13 ≤ p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (n : GeomNormal k X) :
    ∃ T : MinimalModel k X, ∃ Ω, Correction ω T Ω 0 ∧ CanonicalComparison ω T := by
  obtain ⟨T, Ω, Z, c, alt⟩ := resolutionAlternative I.resolution I.ruled h can num n
  have zero : Z = 0 := by
    by_contra nz
    obtain ⟨G⟩ := I.genera T Ω Z c (alt.resolve_right nz) nz
    exact G.impossible large (fun y hy pos ↦ (I.localEstimate T c.minimal y hy pos).bound)
  subst Z
  refine ⟨T, Ω, c, ?_⟩
  intro k3
  have eq := c.formula
  rw [T.regular.line_zero, mul_one] at eq
  exact eq.symm.trans (canonical_unique c.canonical (I.duality T k3.smoothOfRelativeDimension))

end Surfaces.Geonormal
