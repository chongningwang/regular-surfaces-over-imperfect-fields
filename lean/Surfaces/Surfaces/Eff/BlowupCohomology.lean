/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupVanishing
public import Surfaces.Eff.BlowupTower
public import Surfaces.Eff.EdgeVanishing
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-! # First cohomology along point blowups and under domination -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

variable {X Y : Scheme.{u}}

open ProperExcision in
/-- Local vanishing on a basis gives surjectivity of the degree-one edge map. -/
theorem edge_one_surjective (f : X ⟶ Y) (M : X.Modules)
    {ι : Type*} {B : ι → Y.Opens} (basis : TopologicalSpace.Opens.IsBasis (Set.range B))
    (van : ∀ i, Subsingleton (cohomologyOn M 1 (f ⁻¹ᵁ B i))) :
    Function.Surjective (edge f M 1) := by
  let S := ShortComplex.cokernelSequence (Injective.ι M)
  have hs : S.ShortExact :=
    .mk' (ShortComplex.cokernelSequence_exact _) inferInstance inferInstance
  have : (pushforward f).Additive := (pushforward f).additive_of_preserves_binary_products
  obtain ⟨ex, mon⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (pushforward f)).mp inferInstance S hs
  let P := S.map (pushforward f)
  have epi : Epi ((pushforward f).map S.g) := by
    apply Hom.epi_of_surjective_app_of_isBasis _ basis
    intro i
    rw [pushforward_map_app]
    exact CategoryTheory.Sheaf.H'.g_hom_app_surjective (shortExact_map_toSheaf hs)
      (f ⁻¹ᵁ B i) (van i)
  have hp : P.ShortExact := .mk' ex mon epi
  have : S.X₂.presheaf.IsFlasque := isFlasque_of_injective (Injective.under M)
  intro x
  obtain ⟨y, rfl⟩ := cohomologyδ_surjective_of_isFlasque hs 0 1 rfl x
  obtain ⟨z, rfl⟩ := (edge_zero_bijective f S.X₃).surjective y
  refine ⟨_, (edge_delta f hs hp (𝟙 P) 0 z).trans ?_⟩
  change cohomologyδ hs 0 1 rfl (edge f S.X₃ 0 (cohomologyMap (𝟙 _) 0 z)) = _
  rw [← coe_cohomologyMapLinear, cohomologyMapLinear_id, LinearMap.id_apply]

/-- The structure sheaf of the base identifies with its direct image along a contraction. -/
noncomputable def contractionUnitIso (f : X ⟶ Y) [IsContraction f] :
    unit Y ≅ (pushforward f).obj (unit X) := by
  let r : unit Y ⟶ (pushforward f).obj (unit X) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have : IsIso r := by
    apply Hom.isIso_of_isBasis r (B := fun U : Y.affineOpens ↦ U.val)
      (by simpa using Y.isBasis_affineOpens)
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (ConcreteCategory.bijective_of_isIso (f.app U.val))
  exact asIso r

/-- Vanishing on a dominating integral model descends to a normal target. -/
theorem dominated_h1 [IsIntegral X] [IsIntegral Y] [IsNormalScheme Y]
    (f : X ⟶ Y) [IsModification f] (van : Subsingleton (Cohomology (unit X) 1)) :
    Subsingleton (Cohomology (unit Y) 1) := by
  have := Modification.contraction f
  let e := contractionUnitIso f
  have v := (ProperExcision.edge_one f (unit X)).subsingleton
  exact @Equiv.subsingleton _ _
    ((cohomologyFunctor Y 1).mapIso e).addCommGroupIsoToAddEquiv.toEquiv v

/-- A contraction with locally acyclic inverse images preserves H¹ vanishing. -/
theorem contraction_h1 (f : X ⟶ Y) [IsContraction f]
    {ι : Type*} {B : ι → Y.Opens} (basis : TopologicalSpace.Opens.IsBasis (Set.range B))
    (localVan : ∀ i, Subsingleton (cohomologyOn (unit X) 1 (f ⁻¹ᵁ B i)))
    (van : Subsingleton (Cohomology (unit Y) 1)) :
    Subsingleton (Cohomology (unit X) 1) := by
  let e := contractionUnitIso f
  have : Subsingleton (Cohomology ((pushforward f).obj (unit X)) 1) :=
    @Equiv.subsingleton _ _
      ((cohomologyFunctor Y 1).mapIso e.symm).addCommGroupIsoToAddEquiv.toEquiv van
  exact (edge_one_surjective f _ basis localVan).subsingleton

namespace PointBlowup

open reesAlgebra

theorem local_to_global_h1 {R : Type u} [CommRing R]
    (W : Scheme.{u}) [W.Over (Spec (.of R))] [IsProper (W ↘ Spec (.of R))]
    (vanish : ∀ P : PrimeSpectrum R, P.asIdeal.IsMaximal → let S := Localization.AtPrime P.asIdeal
      ∃ (Z : Scheme.{u}) (z : Z ⟶ Spec (.of S)) (g : Z ⟶ W),
        IsPullback g z (W ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) ∧
          Subsingleton (Cohomology (unit Z) 1)) :
    Subsingleton (Cohomology (unit W) 1) := by
  have := Scheme.IsSeparated.of_isSeparated (W ↘ Spec (.of R))
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (W ↘ Spec (.of R))
  let M := Cohomology (unit W) 1
  apply Module.subsingleton_of_localization_maximal (R := R) (M := M)
    (fun P _ ↦ TensorProduct R (Localization.AtPrime P) M)
    (fun P _ ↦ TensorProduct.mk R (Localization.AtPrime P) M 1)
  intro P hP
  let S := Localization.AtPrime P
  obtain ⟨Z, z, g, t, van⟩ := vanish ⟨P, inferInstance⟩ hP
  let _ : Z.Over (Spec (.of S)) := ⟨z⟩
  have sq : IsPullback g (Z ↘ Spec (.of S)) (W ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := t
  let e := cohomologyBaseChangeLinearEquiv sq (unit W) 1
  let a := (cohomologyFunctor Z 1).mapIso (pullbackObjUnitIso g)
  exact ⟨fun _ _ ↦ e.injective ((ConcreteCategory.bijective_of_isIso a.hom).injective
    (van.elim _ _))⟩

private theorem localized_h1 {R : Type u} [CommRing R] (I : Ideal R)
    [IsProper (Proj.toSpecCoeff (grade I))]
    (gen : ∀ P : PrimeSpectrum R, ∃ s : Fin 2 → Localization.AtPrime P.asIdeal,
      Ideal.span (Set.range s) = I.map (algebraMap R (Localization.AtPrime P.asIdeal))) :
    Subsingleton (Cohomology (unit (Proj (grade I))) 1) := by
  let W := Proj (grade I)
  let _ : W.Over (Spec (.of R)) := ⟨Proj.toSpecCoeff (grade I)⟩
  have : IsProper (W ↘ Spec (.of R)) := inferInstanceAs (IsProper (Proj.toSpecCoeff (grade I)))
  apply local_to_global_h1 (R := R) W
  intro P _ S
  obtain ⟨s, hs⟩ := gen P
  exact ⟨_, _, _, isPullback_affineBlowup_of_flat I S, two_generators_h1 hs⟩

private theorem chart_generators (I : Y.IdealSheafData)
    (gen : ∀ x : Y, ∃ s : Fin 2 → Y.presheaf.stalk x, Ideal.span (Set.range s) = I.stalkIdeal x)
    {U : Y.Opens} (hu : IsAffineOpen U) (P : PrimeSpectrum Γ(Y, U)) :
    ∃ s : Fin 2 → Localization.AtPrime P.asIdeal, Ideal.span (Set.range s) =
      (I.ideal ⟨U, hu⟩).map (algebraMap Γ(Y, U) (Localization.AtPrime P.asIdeal)) := by
  obtain ⟨x, rfl⟩ : ∃ x : U, hu.primeIdealOf x = P := hu.isoSpec.hom.surjective P
  let _ := Y.presheaf.algebra_section_stalk x
  have := hu.isLocalization_stalk x
  let p := (hu.primeIdealOf x).asIdeal
  let e := IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (Y.presheaf.stalk x)
  obtain ⟨s, hs⟩ := gen x
  rw [I.stalkIdeal_eq_map_localization ⟨U, hu⟩ x x.property] at hs
  have eq := congrArg (Ideal.map e.symm.toRingEquiv.toRingHom) hs
  rw [Ideal.map_span, ← Set.range_comp, Ideal.map_map] at eq
  refine ⟨_, eq.trans ?_⟩
  have id : e.symm.toRingEquiv.toRingHom.comp e.toRingEquiv.toRingHom =
      RingHom.id (Localization.AtPrime p) := RingHom.ext fun z ↦ e.symm_apply_apply z
  rw [id, Ideal.map_id]

theorem affine_preimage_h1 [IsNoetherian Y] [IsIntegral Y] (y : Y) (cl : IsClosed {y})
    [IsRegularLocalRing (Y.presheaf.stalk y)] (dim : ringKrullDim (Y.presheaf.stalk y) = 2)
    {U : Y.Opens} (hu : IsAffineOpen U) :
    let I := (Y.fromSpecResidueField y).ker
    Subsingleton (cohomologyOn (unit I.blowup) 1 (I.blowupToBase ⁻¹ᵁ U)) := by
  intro I
  have := modification y cl dim
  have gen (x : Y) : ∃ s : Fin 2 → Y.presheaf.stalk x,
      Ideal.span (Set.range s) = I.stalkIdeal x := by
    by_cases hx : x = y
    · exact generators_at y cl dim x hx
    have out : x ∉ I.support := by
      have eq : (I.support : Set Y) = {y} :=
        (Y.fromSpecResidueField y).support_ker.trans (by
          rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
      exact fun m ↦ hx (eq ▸ m : x ∈ ({y} : Set Y))
    rw [I.mem_support_iff_stalkIdeal_ne_top, not_ne_iff] at out
    exact ⟨fun _ ↦ 1, by simp [out]⟩
  have : IsProper (Proj.toSpecCoeff (grade (I.ideal ⟨U, hu⟩))) :=
    MorphismProperty.of_isPullback (I.isPullback_blowupChart_fromSpec hu).flip inferInstance
  have v := localized_h1 _ (chart_generators I gen hu)
  rw [← I.opensRange_blowupChart hu]
  let i := I.blowupChart hu
  let e := cohomologyOnOpensRangeIso i (unit I.blowup) 1 ≪≫
    (cohomologyFunctor _ 1).mapIso (restrictUnitIso i)
  exact @Equiv.subsingleton _ _ e.addCommGroupIsoToAddEquiv.toEquiv v

end PointBlowup

/-- Every tower of regular point blowups over an affine base has vanishing H¹. -/
theorem BlowupTower.h1 [IsNoetherian Y] [IsAffine Y] {r : X ⟶ Y} (t : BlowupTower r) :
    Subsingleton (Cohomology (unit X) 1) := by
  induction t with
  | id => exact subsingleton_cohomology_succ_of_isAffine _ 0
  | @step Z _ _ q rest z cl _ dim ih =>
    have := rest.modification
    have := isNoetherian_of_finiteType q
    let I := (Z.fromSpecResidueField z).ker
    have := PointBlowup.modification z cl dim
    have := PointBlowup.reduced I
    have := (IsModification.birational I.blowupToBase).irreducibleSpace
    have := isIntegral_of_irreducibleSpace_of_isReduced I.blowup
    have := Modification.contraction I.blowupToBase
    exact contraction_h1 I.blowupToBase (B := fun U : Z.affineOpens ↦ U.val)
      (by simpa using Z.isBasis_affineOpens)
      (fun U ↦ PointBlowup.affine_preimage_h1 z cl dim U.property) ih

/-- The regular-base vanishing problem over an affine scheme reduces to domination
by point blowups. The map from the tower to the given model is a modification. -/
theorem rationalModifications_of_domination [IsNoetherian Y] [IsAffine Y]
    (dom : ∀ {W : Scheme.{u}} [IsIntegral W] [IsNormalScheme W] (π : W ⟶ Y)
      [IsModification π], ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (q : Z ⟶ W),
        IsModification q ∧ BlowupTower (q ≫ π)) :
    RationalModifications Y := by
  intro W _ _ π _
  obtain ⟨Z, _, q, _, t⟩ := dom π
  exact dominated_h1 q t.h1

end Surfaces.Eff
