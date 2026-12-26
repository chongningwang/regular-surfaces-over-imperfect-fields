/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ProjectiveDomination
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! # Eliminating indeterminacy by checking stalks on a point blowup tower -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Eff

universe u

open Scheme

/-- A generic morphism extends once it extends at every stalk. No compatibility
between the stalk extensions has to be supplied. -/
theorem extend_from_stalks {S X Y : Scheme.{u}} [IsIntegral X] [Y.IsSeparated] [S.IsSeparated]
    (r : X ⟶ S) (b : Y ⟶ S) [LocallyOfFiniteType b] (φ : Spec X.functionField ⟶ Y)
    (base : φ ≫ b = X.fromSpecStalk (genericPoint X) ≫ r)
    (lifts : ∀ x : X, ∃ l : Spec (X.presheaf.stalk x) ⟶ Y,
      l ≫ b = X.fromSpecStalk x ≫ r ∧
      Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ l = φ) :
    ∃ g : X ⟶ Y, g ≫ b = r ∧ X.fromSpecStalk (genericPoint X) ≫ g = φ := by
  let f := RationalMap.ofFunctionField r b φ base
  have dom : f.domain = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨l, hl, e⟩ := lifts x
    let a := PartialMap.ofFromSpecStalk r b l hl
    have m : x ∈ a.domain := PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
    refine RationalMap.mem_domain.mpr ⟨a, m, RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
    rw [RationalMap.fromFunctionField_toRationalMap, show f = _ from rfl,
      RationalMap.fromFunctionField_ofFunctionField, ← e]
    rw [← PartialMap.fromSpecStalkOfMem_ofFromSpecStalk r b l hl]
    exact (a.SpecMap_stalkSpecializes_fromSpecStalkOfMem m).symm
  have e : X.fromSpecStalk (genericPoint X) ≫ f.toHom dom = φ := by
    rw [RationalMap.fromSpecStalk_genericPoint_toHom, show f = _ from rfl,
      RationalMap.fromFunctionField_ofFunctionField]
  refine ⟨_, ?_, e⟩
  apply ext_of_isDominant (X.fromSpecStalk (genericPoint X))
  rw [← Category.assoc, e, base]

variable (R : Type u) [CommRing R] [IsDomain R]

/-- For each projective point over the fraction field, find a tower on
which it has a lift at every stalk. -/
@[expose] def StalkElimination : Prop :=
  ∀ (n : ℕ) (s : Spec (Spec (.of R)).functionField ⟶ ambient R n),
    s ≫ ambient R n ↘ Spec (.of R) = (Spec (.of R)).fromSpecStalk (genericPoint _) →
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (r : Z ⟶ Spec (.of R)) (_ : IsDominant r),
      BlowupTower r ∧ ∀ x : Z, ∃ l : Spec (Z.presheaf.stalk x) ⟶ ambient R n,
        l ≫ ambient R n ↘ Spec (.of R) = Z.fromSpecStalk x ≫ r ∧
        Spec.map (Z.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ l =
          Spec.map r.functionFieldMap ≫ s

variable {R} [IsNoetherianRing R]

theorem StalkElimination.projective (h : StalkElimination R) : ProjectiveElimination R := by
  intro n U d s eq
  have : Nonempty U := d.nonempty.to_subtype
  let i := U.fromSpecStalkOfMem _ (Scheme.genericPoint_mem U)
  obtain ⟨Z, _, r, _, tower, lifts⟩ := h n (i ≫ s)
    (by rw [Category.assoc, eq, Opens.fromSpecStalkOfMem_ι])
  have := tower.modification
  have := Scheme.IsSeparated.of_isSeparated (ambient R n ↘ Spec (.of R))
  obtain ⟨g, e, eg⟩ := extend_from_stalks r (ambient R n ↘ Spec (.of R))
    (Spec.map r.functionFieldMap ≫ i ≫ s)
    (by rw [Category.assoc, Category.assoc, eq, Opens.fromSpecStalkOfMem_ι,
      Hom.SpecMap_functionFieldMap_fromSpecStalk]) lifts
  let V := r ⁻¹ᵁ U
  have dense : Dense (V : Set Z) := tower.modification.dense_preimage d
  have : Nonempty V := dense.nonempty.to_subtype
  let j := V.fromSpecStalkOfMem _ (Scheme.genericPoint_mem V)
  have : IsDominant (j ≫ V.ι) := by
    rw [Opens.fromSpecStalkOfMem_ι]
    infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion j V.ι
  have : IsReduced V.toScheme := isReduced_of_isOpenImmersion V.ι
  refine ⟨Z, inferInstance, r, tower, g, e, V, dense, r ∣_ U, ?_⟩
  apply ext_of_isDominant j
  have a : j ≫ (r ∣_ U) = Spec.map r.functionFieldMap ≫ i := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      Opens.fromSpecStalkOfMem_ι, Category.assoc, Opens.fromSpecStalkOfMem_ι,
      Hom.SpecMap_functionFieldMap_fromSpecStalk]
  rw [← Category.assoc, Opens.fromSpecStalkOfMem_ι, eg, ← Category.assoc j, a, Category.assoc]

theorem StalkElimination.rational (h : StalkElimination R) :
    RationalModifications (Spec (.of R)) :=
  h.projective.rational

end Surfaces.Eff
