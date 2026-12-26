/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupCohomology
public import Surfaces.Red.Models.Resolution.Minimal
public import Surfaces.Eff.Principalization
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
public import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty

/-! # Domination of arbitrary blowups of a regular local surface -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Eff.QuadraticTransform

universe u

theorem cartier_of_principal {Z : Scheme.{u}} [IsIntegral Z] [IsNoetherian Z]
    (J : Z.IdealSheafData) (gen : genericPoint Z ∉ J.support)
    (pr : ∀ z, (J.stalkIdeal z).IsPrincipal) : J.IsEffectiveCartier := by
  apply Scheme.IdealSheafData.isEffectiveCartier_of_exists_map_germ_eq_span_singleton
  intro z
  obtain ⟨V, hV, hz, -⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ ⊤ from trivial)
  let U : Z.affineOpens := ⟨V, hV⟩
  obtain ⟨a, ha⟩ := (pr z).principal
  refine ⟨U, hz, a, IsSMulRegular.of_ne_zero ?_, (J.stalkIdeal_eq_map U z hz).symm.trans ha⟩
  intro e
  have : Nonempty V := ⟨⟨z, hz⟩⟩
  have zero : J.ideal U = ⊥ := by
    apply (Ideal.map_eq_bot_iff_of_injective (f := (Z.presheaf.germ U z hz).hom)
      (germ_injective_of_isIntegral Z z hz)).mp
    rw [← J.stalkIdeal_eq_map U z hz, ha, e, Ideal.span_singleton_eq_bot]
  apply gen
  rw [J.mem_support_iff_stalkIdeal_ne_top, J.stalkIdeal_eq_map U _ (Scheme.genericPoint_mem V),
    zero, Ideal.map_bot]
  exact bot_ne_top

/-- A nonzero ideal admits a regular point blowup tower factoring through its blowup. -/
theorem dominate_blowup {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (dim : ringKrullDim R = 2) (I : (Spec (.of R)).IdealSheafData) (nz : I ≠ ⊥) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z) (q : Z ⟶ Spec (.of R)),
      BlowupTower q ∧ ∃ f : Z ⟶ I.blowup, f ≫ I.blowupToBase = q := by
  have := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two dim.le
  obtain ⟨Z, int, norm, q, tower, pr⟩ := principalize dim I
  have := tower.modification
  have := isNoetherian_of_finiteType q
  have gen : genericPoint Z ∈ (I.comap q).support.compl := by
    rw [I.compl_support_comap]
    change q (genericPoint Z) ∉ I.support
    rw [q.genericPoint_eq_of_isDominant]
    intro mem
    apply nz
    apply Scheme.IdealSheafData.support_eq_top_iff.mp
    exact top_unique fun x _ ↦ (genericPoint_specializes x).mem_closed I.support.isClosed mem
  have eff := cartier_of_principal _ gen pr
  exact ⟨Z, int, norm, q, tower, I.blowupLift q eff, I.blowupLift_blowupToBase q eff⟩

open Scheme.Modules Surfaces.Red in
/-- Vanishing descends to any normal modification dominated by a blowup
of a nonzero ideal, with no regularity assumption on that blowup. -/
theorem h1_of_blowup_domination {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (dim : ringKrullDim R = 2) {W : Scheme.{u}} [IsIntegral W] [IsNormalScheme W]
    (π : W ⟶ Spec (.of R)) [IsModification π]
    (I : (Spec (.of R)).IdealSheafData) (nz : I ≠ ⊥)
    (s : I.blowup ⟶ W) (over : s ≫ π = I.blowupToBase) :
    Subsingleton (Cohomology (unit W) 1) := by
  have := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two dim.le
  obtain ⟨Z, _, _, q, tower, f, eq⟩ := dominate_blowup dim I nz
  have : IsModification ((f ≫ s) ≫ π) := by
    rw [Category.assoc, over, eq]
    exact tower.modification
  have := modification_of_triangle (f ≫ s) π
  exact dominated_h1 (f ≫ s) tower.h1

end Surfaces.Eff.QuadraticTransform
