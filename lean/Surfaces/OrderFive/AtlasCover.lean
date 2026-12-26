/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.Edges

/-! # The four-chart cover and its common torus -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance : IsScalarTower ell k K := ell_coefficient_tower
local instance (i : Fin 4) : IsOpenImmersion (quotientAtlas.chartInclusion i) :=
  quotientAtlas.chartInclusion_open i
local instance (i j : Fin 4) : IsOpenImmersion (quotientAtlas.left i j) :=
  quotientAtlas.left_open i j

abbrev R (i : Fin 4) := quotientAtlas.ring i
abbrev U (i : Fin 4) : S.Opens := (quotientAtlas.chartInclusion i).opensRange
abbrev B := fixed L (torusRing.restrictScalars ell)

theorem pair_eq (i j : Fin 4) :
    R i ⊔ R j = fixed L ((pair i j).restrictScalars ell) :=
  (AtlasDescent.pair_eq_sup (R := ell) contractedAtlas L 5 field_fifth_power_invariant i j).symm

theorem leB (i : Fin 4) : R i ≤ B := fun _ h ↦ all_torus i h

def overlapMap (i j : Fin 4) : quotientAtlas.overlap i j ⟶ S :=
  quotientAtlas.left i j ≫ quotientAtlas.chartInclusion i

instance (i j : Fin 4) : IsOpenImmersion (overlapMap i j) := by
  unfold overlapMap
  infer_instance

theorem range_overlap (i j : Fin 4) : (overlapMap i j).opensRange = U i ⊓ U j := by
  let e := (quotientAtlas.overlap_isPullback i j).isoPullback
  have h : e.hom ≫ pullback.fst _ _ ≫ quotientAtlas.chartInclusion i = overlapMap i j := by
    rw [← Category.assoc]
    exact congrArg (fun f ↦ f ≫ quotientAtlas.chartInclusion i)
      (quotientAtlas.overlap_isPullback i j).isoPullback_hom_fst
  have same {X : Scheme} {f g : X ⟶ S} [IsOpenImmersion f] [IsOpenImmersion g]
      (e : f = g) : f.opensRange = g.opensRange := by subst g; rfl
  rw [same h.symm]
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact TopologicalSpace.Opens.ext (Scheme.Pullback.range_fst_comp _ _)

def torusMap : Spec (.of B) ⟶ S :=
  specMap (leB 0) ≫ quotientAtlas.chartInclusion (0 : Fin 4)

theorem torus_factor (i j : Fin 4) :
    specMap (sup_le (leB i) (leB j)) ≫ overlapMap i j = torusMap := by
  have glue := congrArg (fun f : quotientAtlas.overlap i (0 : Fin 4) ⟶ S ↦
    specMap (sup_le (leB i) (leB 0)) ≫ f) (quotientAtlas.glueData.glue_condition i (0 : Fin 4))
  change _ ≫ quotientAtlas.transition i (0 : Fin 4) ≫ quotientAtlas.left (0 : Fin 4) i ≫
    quotientAtlas.chartInclusion (0 : Fin 4) =
      _ ≫ quotientAtlas.left i (0 : Fin 4) ≫ quotientAtlas.chartInclusion i at glue
  simp only [PrincipalAtlas.transition, PrincipalAtlas.left, ← Category.assoc, specMap_comp] at glue
  unfold overlapMap PrincipalAtlas.left
  rw [← Category.assoc, specMap_comp]
  exact glue.symm

theorem pair_torus {i j : Fin 4} (h : pair i j = torusRing) :
    IsIso (specMap (sup_le (leB i) (leB j))) := by
  apply specMap_isIso_of_eq
  rw [pair_eq, h]

instance : IsOpenImmersion torusMap := by
  have := pair_torus diag02
  rw [← torus_factor 0 2]
  infer_instance

theorem diag {i j : Fin 4} (h : pair i j = torusRing) :
    U i ⊓ U j = torusMap.opensRange := by
  have := pair_torus h
  rw [← range_overlap]
  apply TopologicalSpace.Opens.ext
  change Set.range ⇑(overlapMap i j) = Set.range ⇑torusMap
  rw [← torus_factor i j]
  exact congrArg (fun V : S.Opens ↦ (V : Set S))
    (Scheme.Hom.opensRange_comp_of_isIso (specMap (sup_le (leB i) (leB j))) (overlapMap i j)).symm

theorem in_all (i : Fin 4) : torusMap.opensRange ≤ U i := by
  intro x hx
  obtain ⟨p, rfl⟩ := hx
  exact ⟨quotientAtlas.left i i (specMap (sup_le (leB i) (leB i)) p),
    congrArg (fun f : Spec (.of B) ⟶ S ↦ f p) (torus_factor i i)⟩

end
end Surfaces.Eff.OrderFive.Residue
