/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.Minimal
public import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-! # Strict transforms on regular resolutions of normal surfaces -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Modification

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsModification f]

omit [IsIntegral Y] in
private theorem iso_of_section (U : Y.Opens) (s : U.toScheme ⟶ X)
    (hs : s ≫ f = U.ι) [IsDominant s] : IsIso (f ∣_ U) := by
  let V := f ⁻¹ᵁ U
  have h : 𝟙 U.toScheme ≫ U.ι = s ≫ f := by rw [Category.id_comp, hs]
  let j := (isPullback_morphismRestrict f U).lift _ _ h
  have e : j ≫ (f ∣_ U) = 𝟙 U.toScheme := IsPullback.lift_fst _ _ _ _
  have e' : j ≫ V.ι = s := IsPullback.lift_snd _ _ _ _
  have : IsDominant j := by
    constructor
    apply V.ι.isOpenEmbedding.isInducing.dense_iff.mpr
    rw [← Set.range_comp]
    change ∀ x : V, V.ι x ∈ closure (Set.range ⇑(j ≫ V.ι))
    rw [e']
    exact fun _ ↦ s.denseRange _
  refine ⟨j, ?_, e⟩
  apply ext_of_isDominant_of_isSeparated (f ∣_ U) _ j
  · rw [← Category.assoc, e, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, e, Category.id_comp, Category.comp_id]

/-- The properness criterion extends the inverse over a valuation stalk.
Spreading this lift out gives an isomorphism on an open neighborhood. -/
theorem iso_near (y : Y) [ValuationRing (Y.presheaf.stalk y)] :
    ∃ U : Y.Opens, y ∈ U ∧ IsIso (f ∣_ U) := by
  have : IsIso f.functionFieldMap :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective f)
  let φ := inv (Spec.map f.functionFieldMap) ≫ X.fromSpecStalk (genericPoint X)
  have e : φ ≫ f = Y.fromSpecStalk (genericPoint Y) := by
    dsimp [φ]
    rw [Category.assoc, ← f.SpecMap_functionFieldMap_fromSpecStalk, IsIso.inv_hom_id_assoc]
  let sq : ValuativeCommSq f := {
    R := Y.presheaf.stalk y
    commRing := inferInstanceAs (CommRing (Y.presheaf.stalk y))
    domain := inferInstanceAs (IsDomain (Y.presheaf.stalk y))
    valuationRing := inferInstanceAs (ValuationRing (Y.presheaf.stalk y))
    K := Y.functionField
    field := inferInstanceAs (Field Y.functionField)
    algebra := inferInstanceAs (Algebra (Y.presheaf.stalk y) Y.functionField)
    isFractionRing := inferInstanceAs (IsFractionRing (Y.presheaf.stalk y) Y.functionField)
    i₁ := φ
    i₂ := Y.fromSpecStalk y
    commSq := ⟨by
      rw [e, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y)]
      rfl⟩ }
  let lift := ((UniversallyClosed.eq_valuativeCriterion.le _ _ f inferInstance).1
    sq).exists_lift.some
  have comp : lift.l ≫ f = Y.fromSpecStalk y ≫ 𝟙 Y := by
    rw [Category.comp_id]
    exact lift.fac_right
  let a := Scheme.PartialMap.ofFromSpecStalk (𝟙 Y) f lift.l comp
  have hy : y ∈ a.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
  have fac : a.hom ≫ f = a.domain.ι := by
    simpa using Scheme.PartialMap.ofFromSpecStalk_comp (𝟙 Y) f lift.l comp
  have g : a.domain.fromSpecStalkOfMem y hy ≫ a.hom = lift.l :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk _ _ _ _
  have : IsDominant a.hom := by
    let t := Spec.map (Y.presheaf.stalkSpecializes (genericPoint_specializes y))
    have eq : (t ≫ a.domain.fromSpecStalkOfMem y hy) ≫ a.hom = φ := by
      rw [Category.assoc, g]
      exact lift.fac_left
    have : IsDominant ((t ≫ a.domain.fromSpecStalkOfMem y hy) ≫ a.hom) := by
      rw [eq]
      dsimp [φ]
      infer_instance
    exact IsDominant.of_comp (t ≫ a.domain.fromSpecStalkOfMem y hy) a.hom
  exact ⟨a.domain, hy, iso_of_section f _ a.hom fac⟩

variable [IsNormalScheme Y] [IsLocallyNoetherian Y]

theorem unique_prime (j : CodimensionOnePoint Y) :
    ∃! i : CodimensionOnePoint X, f (i : X) = (j : Y) := by
  have := IsNormalScheme.isDiscreteValuationRing_stalk (j : Y) j.property
  obtain ⟨U, mem, iso⟩ := iso_near f (j : Y)
  obtain ⟨x, hx⟩ := (f ∣_ U).homeomorph.surjective ⟨j, mem⟩
  have e : f x.val = (j : Y) :=
    (morphismRestrict_base_coe f U x).symm.trans (congrArg Subtype.val hx)
  have ht : Order.coheight x.val = 1 := by
    change Order.coheight ((f ⁻¹ᵁ U).ι x) = 1
    rw [coheight_eq_of_isOpenImmersion, ← coheight_eq_of_isOpenImmersion (f ∣_ U),
      ← coheight_eq_of_isOpenImmersion U.ι]
    change Order.coheight ((f ∣_ U).homeomorph x).val = 1
    rw [hx]
    exact j.property
  refine ⟨⟨x.val, ht⟩, e, fun i hi ↦ ?_⟩
  have m : (i : X) ∈ f ⁻¹ᵁ U := show f (i : X) ∈ U from hi.symm ▸ mem
  have h : (f ∣_ U).homeomorph ⟨i, m⟩ = (f ∣_ U).homeomorph x :=
    Subtype.ext ((morphismRestrict_base_coe f U ⟨i, m⟩).trans
      ((hi.trans e.symm).trans (morphismRestrict_base_coe f U x).symm))
  have eq : (i : X) = x.val := congrArg Subtype.val ((f ∣_ U).homeomorph.injective h)
  exact Subtype.ext eq

/-- Send a prime to the unique prime over its generic point. -/
def strictPrime : CodimensionOnePoint Y ↪ CodimensionOnePoint X where
  toFun j := (unique_prime f j).choose
  inj' := by
    intro i j e
    apply Subtype.ext
    exact (unique_prime f i).choose_spec.1.symm.trans
      ((congrArg (fun a : CodimensionOnePoint X ↦ f (a : X)) e).trans
        (unique_prime f j).choose_spec.1)

theorem strictPrime_image (j : CodimensionOnePoint Y) :
    f (strictPrime f j : X) = (j : Y) := (unique_prime f j).choose_spec.1

/-- The strict transform keeps multiplicities and adds no exceptional components. -/
def strict : SchemeWeilDivisor Y →ₗ[ℤ] SchemeWeilDivisor X :=
  (Finsupp.embDomain.addMonoidHom (strictPrime f)).toIntLinearMap

theorem strict_injective : Function.Injective (strict f) :=
  Finsupp.embDomain_injective (strictPrime f)

theorem strict_coeff (D : SchemeWeilDivisor Y) (j : CodimensionOnePoint Y) :
    strict f D (strictPrime f j) = D j := Finsupp.embDomain_apply_self _ _ _

theorem strict_zero (D : SchemeWeilDivisor Y) (i : CodimensionOnePoint X)
    (hi : i ∉ Set.range (strictPrime f)) : strict f D i = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ hi

theorem strict_effective {D : SchemeWeilDivisor Y} (pos : 0 ≤ D) :
    ∀ i, 0 ≤ strict f D i := by
  intro i
  by_cases h : i ∈ Set.range (strictPrime f)
  · obtain ⟨j, rfl⟩ := h
    rw [strict_coeff]
    exact pos j
  rw [strict_zero f _ _ h]

end Surfaces.Red.Modification
