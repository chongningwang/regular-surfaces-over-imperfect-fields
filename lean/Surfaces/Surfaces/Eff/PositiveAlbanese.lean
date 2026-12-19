/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.EndpointTest
public import Surfaces.Eff.Separable

/-! # Triviality of the Albanese at a positive endpoint

Only the geometrically normal branch needs the ruled-surface theorem,
applied over the algebraic closure. In the other branch a nonzero
boundary contradicts adjunction on the resolution of a finite witness.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification

/-- The genus-zero curve consequence of the classification of smooth
projective surfaces of negative Kodaira dimension. -/
@[expose] def SmoothRationalCurve (F : Type u) [Field F] [IsAlgClosed F] : Prop :=
  ∀ {S : Scheme.{u}} [S.Over (Spec (.of F))] (s : RegularSurface F S)
    (Ω : InvertibleSheaf S) (K H : SchemeWeilDivisor S), IsCanonical F S Ω →
    s.line K = mk Ω → NegativeTest s K H → ∃ i : CodimensionOnePoint S, curveGenus F i = 0

variable {k : Type u} [Field k] {A : Model k} {p : ℕ}

theorem PositiveEnd.normal [Fact p.Prime] [CharP k p]
    (pt : PositiveEnd A) (nt : ¬ TrivialAlbanese k A.X)
    (test : RootNormality k p)
    (th : ∀ (F : Type u) [Field F] [CharP F p], ResolutionTheory F) :
    GeomNormal k A.X := by
  by_contra nn
  obtain ⟨ω, can, rep⟩ := pt.1
  obtain ⟨b, C, form⟩ := finite_cover test A.regular can nn
  have := b.characteristic
  have : IsProper (b.Y ↘ Spec (.of b.F)) := b.proper
  have amp := b.ample A.regular
  obtain ⟨R₀⟩ := (th b.F).resolve (b.dimension A.regular) amp b.constants
  obtain ⟨R, -, -, min⟩ := R₀.exists_minimal
  obtain ⟨Ω, dual⟩ := (th b.F).canonical R.regular
  have := R.regular.integral
  obtain ⟨K, E, eq, -, eff, lift⟩ := form.boundary.lift R (th b.F).restrict amp min dual
  rw [← rep] at lift
  have pos := (strict_part R form.boundary.1).effective
  have zero := pt.no_boundary nt b.v b.comm amp min dual eq
    (fun i ↦ by
      rw [Finsupp.add_apply]
      exact add_nonneg (scaled_effective pos _ i) (eff i)) lift
  have ne : strict R.σ C ≠ 0 := fun z ↦ form.boundary.2.1
    (strict_injective R.σ (z.trans (map_zero _).symm))
  exact scaled_nonzero pos ne eff (Nat.sub_pos_of_lt (Fact.out (p := p.Prime)).one_lt) zero

theorem PositiveEnd.trivial_of_normal (pt : PositiveEnd A) (n : GeomNormal k A.X)
    (th : ResolutionTheory (AlgebraicClosure k))
    (change : CanonicalBaseChange k (AlgebraicClosure k))
    (ruled : SmoothRationalCurve (AlgebraicClosure k)) : TrivialAlbanese k A.X := by
  by_contra nt
  let F := AlgebraicClosure k
  let _ := Extend.over k F A.X
  have := n _ _ _ (Extend.square k F A.X)
  have := (n.integral A.regular).geometrically_isIntegral _ _ _ (Extend.square k F A.X)
  have : IsProper (Extend k F A.X ↘ Spec (.of F)) := Extend.proper F A.regular
  have := isNoetherian_of_finiteType (Extend k F A.X ↘ Spec (.of F))
  have : IsIntegralHom (Spec.algebraMap k F) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  obtain ⟨ω, can, rep⟩ := pt.1
  have amp := Extend.ample F A.regular
  obtain ⟨R₀⟩ := th.resolve (Extend.dimension F A.regular) amp (Extend.constants F A.regular)
  obtain ⟨R, -, -, min⟩ := R₀.exists_minimal
  obtain ⟨Ω, dual⟩ := th.canonical R.regular
  obtain ⟨D, supp, lift⟩ := WeilRestriction.cartier th.restrict R _ Ω (change A.regular ω can) dual
  have eff := correction_effective amp min dual supp lift
  obtain ⟨K, eq⟩ := R.regular.line_surjective (mk Ω)
  rw [← pullback_mk, ← rep, ← eq, ← R.regular.line_add] at lift
  obtain ⟨⟨H, t⟩, -, gen, -⟩ := pt.after nt _ (Extend.square k F A.X).w amp min dual eq eff lift
  obtain ⟨i, genus⟩ := ruled _ _ _ _ dual eq t
  have ge := gen i
  have pos : 0 < weight F i := R.regular.weight_positive i
  rw [genus] at ge
  omega

/-- Common inputs over fields of a given positive characteristic. -/
structure SurfaceInputs (p : ℕ) [Fact p.Prime] : Prop where
  geometry : ∀ (F : Type u) [Field F] [CharP F p], SurfaceGeometry F
  normality : ∀ (F : Type u) [Field F] [CharP F p], RootNormality F p
  change : ∀ (F K : Type u) [Field F] [Field K] [CharP F p] [Algebra F K],
    CanonicalBaseChange F K
  ruled : ∀ (F : Type u) [Field F] [CharP F p] [IsAlgClosed F], SmoothRationalCurve F

theorem SurfaceInputs.resolution [Fact p.Prime] (th : SurfaceInputs.{u} p)
    (F : Type u) [Field F] [CharP F p] : ResolutionTheory F :=
  (th.geometry F).toResolutionTheory

theorem PositiveEnd.trivial [Fact p.Prime] [CharP k p]
    (pt : PositiveEnd A) (th : SurfaceInputs.{u} p) : TrivialAlbanese k A.X := by
  by_contra nt
  have n := pt.normal nt (th.normality k) th.resolution
  have : CharP (AlgebraicClosure k) p :=
    charP_of_injective_ringHom (algebraMap k (AlgebraicClosure k)).injective p
  exact nt (pt.trivial_of_normal n (th.resolution _) (th.change _ _) (th.ruled _))

end Surfaces.Eff
