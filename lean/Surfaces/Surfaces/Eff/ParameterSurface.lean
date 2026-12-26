/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalChange
public import Surfaces.Eff.ActionBase
public import Surfaces.Eff.GenericFiber
public import Surfaces.Eff.NormalInputs

/-! # The surface over a generic parameter

The parameter is the generic point of a smooth scheme. Regularity follows
by smooth pullback and the stalk isomorphisms of a flat preimmersion.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Extension of a birational selfmap of a minimal surface. The dense
subscheme V may be a generic fiber, with no finite type condition. -/
@[expose] def MinimalMaps (k : Type u) [Field k] : Prop :=
  ∀ {Y V : Scheme.{u}} [Y.Over (Spec (.of k))] [IsIntegral V], RegularSurface k Y →
    ∀ (ω : InvertibleSheaf Y), IsCanonical k Y ω → NumTrivial k Y (mk ω) →
    ∀ (i : V ⟶ Y) [Flat i] [IsPreimmersion i] [IsDominant i] (σ : V ≅ V),
      σ.hom ≫ i ≫ (Y ↘ Spec (.of k)) = i ≫ (Y ↘ Spec (.of k)) →
      ∃ q : Y ⟶ Y, i ≫ q = σ.hom ≫ i ∧ q ≫ (Y ↘ Spec (.of k)) = Y ↘ Spec (.of k)

namespace Extend

variable [Algebra k K] {A : Over (Spec (.of k))} [Smooth A.hom]
  (b : Over.mk (Spec.algebraMap k K) ⟶ A) [IsPreimmersion b.left] [Flat b.left]

include b

theorem regular_parameter (h : RegularSurface k X) :
    let _ := over k K X
    RegularSurface K (Extend k K X) := by
  intro _
  let U := X.asOver (Spec (.of k))
  let j := (U ◁ b).left
  have : IsPreimmersion j :=
    MorphismProperty.of_isPullback (Family.left_square U b).flip inferInstance
  have : Flat j := MorphismProperty.of_isPullback (Family.left_square U b).flip inferInstance
  have := h.proper
  have := h.regular
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : IsLocallyNoetherian U.left := inferInstanceAs (IsLocallyNoetherian X)
  have : ∀ x : U.left, IsRegularLocalRing (U.left.presheaf.stalk x) := h.regular
  have r (x : Extend k K X) : IsRegularLocalRing ((Extend k K X).presheaf.stalk x) := by
    have := stalk_iso_of_flat_preimmersion j x
    have : Smooth (CartesianMonoidalCategory.fst U A).left := by
      rw [Over.fst_left]; infer_instance
    have := isRegularLocalRing_stalk_of_smooth (CartesianMonoidalCategory.fst U A).left (j x)
    exact IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv
  have := irreducible K h
  have := proper K h
  have := LocallyOfFiniteType.isLocallyNoetherian (base k K X)
  have : TauCeti.AlgebraicGeometry.IsRegular (Extend k K X) := ⟨r⟩
  obtain ⟨a, ha⟩ := h.ample
  have : IsAffineHom (fst k K X) := MorphismProperty.of_isPullback (square k K X).flip
    inferInstance
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced _, dimension K h, r, proper K h,
    ⟨_, LinearSystem.ample_inverse (fst k K X) ha⟩, constants K h⟩

theorem extend_map (th : MinimalMaps K)
    (h : RegularSurface k X) {ω : InvertibleSheaf X} (can : IsCanonical k X ω)
    {n : ℕ} (pos : 0 < n) (tor : mk ω ^ n = 1)
    {V : Scheme.{u}} [IsIntegral V] (i : V ⟶ Extend k K X) [Flat i]
    [IsPreimmersion i] [IsDominant i] (σ : V ≅ V)
    (overK : σ.hom ≫ i ≫ base k K X = i ≫ base k K X) :
    ∃ q : Extend k K X ⟶ Extend k K X, i ≫ q = σ.hom ≫ i ∧ q ≫ base k K X = base k K X := by
  let _ := over k K X
  have reg := regular_parameter b h
  have := reg.proper
  refine th reg _ (canonicalBaseChange k K h ω can) (torsion_numTrivial pos ?_) i σ overK
  rw [← pullback_mk, ← pullback_pow, tor, pullback_one]

end Extend

end Surfaces.Eff
