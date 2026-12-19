/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TransversePencil
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-! # The generic fiber of a contraction to a curve
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

variable {X B : Scheme.{u}}

theorem valuation_stalk (k : Type u) [Field k] (B : Scheme.{u})
    [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsNormalScheme B] :
    ∀ b : B, ValuationRing (B.presheaf.stalk b) := by
  have := Scheme.IsCurveOver.isNoetherian k B
  have (t : CodimensionOnePoint B) : IsDiscreteValuationRing (B.presheaf.stalk (t : B)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  exact Scheme.IsCurveOver.valuationRing_stalk k B

theorem generic_residue (B : Scheme.{u}) [IsIntegral B] :
    IsIso (B.residue (genericPoint B)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_, B.residue_surjective _⟩
  exact (show B.functionField →+* B.residueField (genericPoint B) from
    (B.residue _).hom).injective

theorem flat_generic (B : Scheme.{u}) [IsIntegral B] :
    Flat (B.fromSpecResidueField (genericPoint B)) := by
  apply Flat.of_stalkMap
  intro x
  have e := Scheme.fromSpecResidueField_apply (genericPoint B) x
  have field : IsField (B.presheaf.stalk (B.fromSpecResidueField (genericPoint B) x)) :=
    by
      rw [e]
      exact Field.toIsField B.functionField
  let _ := field.toField
  rw [RingHom.Flat]
  infer_instance

theorem stalk_iso_of_flat_preimmersion (i : X ⟶ B) [IsPreimmersion i] [Flat i] (x : X) :
    IsIso (i.stalkMap x) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_, i.stalkMap_surjective x⟩
  algebraize [(i.stalkMap x).hom]
  have : Module.FaithfullyFlat (B.presheaf.stalk (i x)) (X.presheaf.stalk x) :=
    i.faithfullyFlat_stalkMap x (Flat.stalkMap i x)
  exact FaithfulSMul.algebraMap_injective (B.presheaf.stalk (i x)) (X.presheaf.stalk x)

theorem generic_embedding {X Y : Scheme.{u}} [IsIntegral X] (i : Y ⟶ X)
    [IsPreimmersion i] [Flat i] (mem : genericPoint X ∈ Set.range i) :
    IsIntegral Y ∧ IsDominant i := by
  obtain ⟨y, hy⟩ := mem
  have gen : IsGenericPoint y (Set.univ : Set Y) := by
    apply Set.eq_univ_of_forall
    intro z
    rw [← specializes_iff_mem_closure, ← i.isEmbedding.specializes_iff, hy]
    exact genericPoint_specializes _
  have irr := (irreducibleSpace_def Y).mpr gen.isIrreducible
  have red (z : Y) : _root_.IsReduced (Y.presheaf.stalk z) := by
    have := stalk_iso_of_flat_preimmersion i z
    exact isReduced_of_injective (inv (i.stalkMap z)).hom
      ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).1
  have int := (isIntegral_iff_irreducibleSpace_and_isReduced Y).mpr
    ⟨irr, isReduced_of_isReduced_stalk Y⟩
  refine ⟨int, isDominant_iff_genericPoint_eq.mpr ?_⟩
  rw [(genericPoint_spec Y).eq gen, hy]

variable [IsIntegral B] (g : X ⟶ B)

theorem generic_fiber_integral [IsIntegral X] [IsDominant g] :
    IsIntegral (g.fiber (genericPoint B)) ∧ IsDominant (g.fiberι (genericPoint B)) := by
  have := flat_generic B
  have : Flat (g.fiberι (genericPoint B)) :=
    inferInstanceAs (Flat (Limits.pullback.fst g (B.fromSpecResidueField (genericPoint B))))
  apply generic_embedding
  rw [g.range_fiberι]
  exact g.genericPoint_eq_of_isDominant

theorem generic_constants [IsContraction g] :
    let _ := g.fiberOverSpecResidueField (genericPoint B)
    Function.Bijective (baseRingToGlobalSections (B.residueField (genericPoint B))
      (g.fiber (genericPoint B))) := by
  intro _
  have := flat_generic B
  exact exact_of_iso (isIso_app_pullback_snd_of_flat g (B.fromSpecResidueField (genericPoint B))
    (fun _ ↦ inferInstance) ⊤)

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [B.Over (Spec (.of k))]
  [B.IsCurveOver k] [IsContraction g]

omit [IsIntegral B] in
theorem surface_fiber_dimension (h : RegularSurface k X) (b : B) :
    topologicalKrullDim (g.fiber b) ≤ 1 := by
  have := h.integral
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let i := g.fiberι b
  have strict : StrictMono i := by
    intro x y le
    rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes,
      i.isEmbedding.specializes_iff, i.isEmbedding.specializes_iff]
    exact ⟨Scheme.le_iff_specializes.mp le.le, mt Scheme.le_iff_specializes.mpr le.not_ge⟩
  have eq (x : g.fiber b) : g (i x) = b := by
    have mem : i x ∈ Set.range (g.fiberι b) := Set.mem_range_self x
    rwa [g.range_fiberι] at mem
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  by_cases e : b = genericPoint B
  · refine iSup_le fun x ↦ WithBot.coe_le_coe.mpr ?_
    obtain ⟨y, hy, cl⟩ := isClosed_closure.exists_closed_singleton
      (Set.singleton_nonempty (i x)).closure
    have lt : y < i x := by
      have sp := specializes_iff_mem_closure.mpr hy
      refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp) (fun rev ↦ ?_)
      have same := ((Scheme.le_iff_specializes.mp rev).antisymm sp).eq
      have cl' := g.isClosedMap _ cl
      rw [Set.image_singleton, same, eq, e] at cl'
      exact curve_generic_not_closed k cl'
    have bound := (Order.coheight_add_one_le lt).trans (h.bound y)
    have cmp := Order.coheight_le_coheight_apply_of_strictMono i strict x
    exact cmp.trans ((ENat.add_le_add_iff_right ENat.one_ne_top).mp
      (bound.trans (by norm_num)))
  rw [← Order.krullDim_eq_iSup_coheight, Order.krullDim_eq_iSup_height]
  refine iSup_le fun x ↦ WithBot.coe_le_coe.mpr ?_
  have lt : i x < genericPoint X := by
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr (genericPoint_specializes _)) ?_
    intro rev
    have same := ((Scheme.le_iff_specializes.mp rev).antisymm (genericPoint_specializes _)).eq
    exact e ((eq x).symm.trans ((congrArg g same).trans g.genericPoint_eq_of_isDominant))
  have dim : Order.height (genericPoint X) ≤ 2 := by
    exact WithBot.coe_le_coe.mp
      ((TauCeti.height_le_topologicalKrullDim (genericPoint X)).trans_eq h.dimension)
  have bound := (Order.height_add_one_le lt).trans dim
  exact (Order.height_le_height_apply_of_strictMono i strict x).trans
    ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (bound.trans (by norm_num)))

end Surfaces.Eff
