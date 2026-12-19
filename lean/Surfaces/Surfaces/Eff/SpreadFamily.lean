/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GenericFiber

/-! # Spreading a morphism from a dense flat preimmersion

For each point of the source the map of local rings is an isomorphism.
Spread out over the corresponding stalk, then identify the resulting
rational maps at the generic point. The maximal domain of definition
contains the entire source.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme

variable {V X Y S : Scheme.{u}} [IsIntegral X] [IsIntegral V]
  {i : V ⟶ X} [IsPreimmersion i] [Flat i] [IsDominant i]

theorem partial_at (p : X ⟶ S) (q : Y ⟶ S) [LocallyOfFiniteType q]
    (f : V ⟶ Y) (w : f ≫ q = i ≫ p) (x : V) :
    ∃ g : X.PartialMap Y, g.IsOver p q ∧ i x ∈ g.domain ∧
      Spec.map i.functionFieldMap ≫ g.fromFunctionField =
        V.fromSpecStalk (genericPoint V) ≫ f := by
  have := stalk_iso_of_flat_preimmersion i x
  let b := Spec.map (i.stalkMap x)
  have : IsIso b := inferInstanceAs (IsIso (Spec.map (i.stalkMap x)))
  let φ := inv b ≫ V.fromSpecStalk x ≫ f
  have hφ : φ ≫ q = X.fromSpecStalk (i x) ≫ p := by
    rw [show φ = _ from rfl, Category.assoc, Category.assoc, w,
      IsIso.inv_comp_eq, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ p) (SpecMap_stalkMap_fromSpecStalk i).symm
  let g := PartialMap.ofFromSpecStalk p q φ hφ
  have mem : i x ∈ g.domain := PartialMap.mem_domain_ofFromSpecStalk p q φ hφ
  refine ⟨g, ⟨PartialMap.ofFromSpecStalk_comp p q φ hφ⟩, mem, ?_⟩
  let s := genericPoint_specializes x
  have eq : Spec.map i.functionFieldMap ≫
      g.domain.fromSpecStalkOfMem (genericPoint X) ((genericPoint_specializes _).mem_open
        g.domain.isOpen g.dense_domain.nonempty.choose_spec) =
      Spec.map (V.presheaf.stalkSpecializes s) ≫ b ≫ g.domain.fromSpecStalkOfMem _ mem := by
    rw [← cancel_mono g.domain.ι]
    simp only [b, Category.assoc, Opens.fromSpecStalkOfMem_ι,
      i.SpecMap_functionFieldMap_fromSpecStalk,
      SpecMap_stalkMap_fromSpecStalk, SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  have val : g.domain.fromSpecStalkOfMem _ mem ≫ g.hom = φ :=
    PartialMap.fromSpecStalkOfMem_ofFromSpecStalk p q φ hφ
  rw [PartialMap.fromFunctionField, PartialMap.fromSpecStalkOfMem, ← Category.assoc, eq,
    Category.assoc, Category.assoc, val]
  rw [show φ = _ from rfl, IsIso.hom_inv_id_assoc, SpecMap_stalkSpecializes_fromSpecStalk_assoc]

theorem spread_preimmersion (p : X ⟶ S) (q : Y ⟶ S) [S.IsSeparated] [Y.IsSeparated]
    [LocallyOfFiniteType q] (f : V ⟶ Y) (w : f ≫ q = i ≫ p) :
    ∃ (U : X.Opens) (j : V ⟶ U.toScheme) (g : U.toScheme ⟶ Y),
      j ≫ U.ι = i ∧ j ≫ g = f ∧ g ≫ q = U.ι ≫ p := by
  have := stalk_iso_of_flat_preimmersion i (genericPoint V)
  choose a ha mem eq using partial_at p q f w
  let b := (a (genericPoint V)).toRationalMap
  have over : b.IsOver p q := by
    have := ha (genericPoint V)
    unfold b
    infer_instance
  have val : Spec.map i.functionFieldMap ≫ b.fromFunctionField =
      V.fromSpecStalk (genericPoint V) ≫ f := by
    rw [show b = _ from rfl, RationalMap.fromFunctionField_toRationalMap]
    exact eq _
  let r := b.toPartialMap
  have sub : Set.range i ⊆ Set.range r.domain.ι := by
    rw [r.domain.range_ι, show r.domain = b.domain from b.toPartialMap_domain]
    rintro _ ⟨x, rfl⟩
    refine RationalMap.mem_domain.mpr ⟨a x, mem x, ?_⟩
    apply RationalMap.eq_of_fromFunctionField_eq
    rw [← cancel_epi (Spec.map i.functionFieldMap),
      RationalMap.fromFunctionField_toRationalMap, eq, val]
  let j := IsOpenImmersion.lift r.domain.ι i sub
  have hj : j ≫ r.domain.ι = i := IsOpenImmersion.lift_fac ..
  refine ⟨r.domain, j, r.hom, hj, ?_, r.over p q⟩
  have e : Spec.map i.functionFieldMap ≫ r.fromFunctionField =
      V.fromSpecStalk (genericPoint V) ≫ f := by
    rw [← RationalMap.fromFunctionField_toRationalMap, b.toRationalMap_toPartialMap]
    exact val
  apply ext_of_isDominant (V.fromSpecStalk (genericPoint V))
  rw [← e, PartialMap.fromFunctionField, PartialMap.fromSpecStalkOfMem, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [← cancel_mono r.domain.ι, Category.assoc, Category.assoc, hj,
    Opens.fromSpecStalkOfMem_ι, i.SpecMap_functionFieldMap_fromSpecStalk]

end Surfaces.Eff
