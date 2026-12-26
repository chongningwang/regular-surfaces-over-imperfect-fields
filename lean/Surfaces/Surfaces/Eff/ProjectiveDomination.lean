/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupCohomology
public import Surfaces.Eff.SteinModification
public import Surfaces.Red.Models.Resolution.Minimal
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Domination reduces to eliminating rational maps into projective space -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff

universe u

variable (R : Type u) [CommRing R]

noncomputable abbrev ambient (n : ℕ) :=
  Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R))

/-- Eliminate the indeterminacy of a rational section of projective space.
Agreement is required only after restriction to a dense open. -/
@[expose] def ProjectiveElimination : Prop :=
  ∀ (n : ℕ) (U : (Spec (.of R)).Opens), Dense (U : Set (Spec (.of R))) →
    ∀ s : U.toScheme ⟶ ambient R n, s ≫ ambient R n ↘ Spec (.of R) = U.ι →
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (r : Z ⟶ Spec (.of R)) (_ : BlowupTower r)
      (g : Z ⟶ ambient R n), g ≫ ambient R n ↘ Spec (.of R) = r ∧
      ∃ (V : Z.Opens) (_ : Dense (V : Set Z)) (a : V.toScheme ⟶ U.toScheme),
        V.ι ≫ g = a ≫ s

variable {R} [IsNoetherianRing R]

theorem ProjectiveElimination.dominate (h : ProjectiveElimination R)
    {W : Scheme.{u}} [IsIntegral W] (π : W ⟶ Spec (.of R)) [IsModification π] :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (q : Z ⟶ W),
        IsModification q ∧ BlowupTower (q ≫ π) := by
  obtain ⟨Y, _, p, _, _, _, eq⟩ := exists_projectiveModification π
  obtain ⟨n, i, _, hi⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion_pi (X := Y) (R := R)
  have over : i ≫ ambient R n ↘ Spec (.of R) = p ≫ π := HomIsOver.comp_over.trans eq
  let b := p ≫ π
  have : IsModification b := inferInstanceAs (IsModification (p ≫ π))
  obtain ⟨U, d, _, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := b)
  let t := inv (b ∣_ U) ≫ (b ⁻¹ᵁ U).ι
  have sec : (t ≫ i) ≫ ambient R n ↘ Spec (.of R) = U.ι := by
    rw [Category.assoc, over]
    change (inv (b ∣_ U) ≫ _) ≫ b = _
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  obtain ⟨Z, _, r, tower, g, hg, V, dv, a, ha⟩ := h n U d (t ≫ i) sec
  have : IsDominant V.ι := (by
    rw [isDominant_iff]
    change Dense (Set.range V.ι)
    rw [Scheme.Opens.range_ι]; exact dv)
  have := IsSchemeTheoreticallyDominant.of_isDominant V.ι
  have ker : i.ker ≤ g.ker := by
    rw [← Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant V.ι g, ha, ← Category.assoc]
    exact Scheme.Hom.le_ker_comp _ _
  let q := IsClosedImmersion.lift i g ker
  have e : (q ≫ p) ≫ π = r := by
    rw [Category.assoc, ← over, ← Category.assoc, IsClosedImmersion.lift_fac, hg]
  rw [← e] at tower
  have := tower.modification
  exact ⟨Z, inferInstance, q ≫ p, modification_of_triangle _ π, tower⟩

theorem ProjectiveElimination.rational (h : ProjectiveElimination R) :
    RationalModifications (Spec (.of R)) :=
  rationalModifications_of_domination fun π ↦ h.dominate π

end Surfaces.Eff
