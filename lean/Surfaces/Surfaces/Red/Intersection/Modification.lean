/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Euler
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-! # Restricting line bundles along modifications of possibly singular curves -/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Red.Modification

universe u

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]

include k in
theorem trivial_on_finite [IsFinite (X ↘ Spec (.of k))] (L : InvertibleSheaf X) :
    Nonempty (L.obj ≅ 𝟙_ X.Modules) := by
  let F := InvertibleSheaf.toFixedRankOne X
  obtain ⟨a⟩ := FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isFinite k (F.obj L)
  obtain ⟨b⟩ := FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isFinite k
    (F.obj (InvertibleSheaf.trivial X))
  let e := (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
    ((FiniteLocallyFreeSheaf.isConstantRank X 1).ι.mapIso (a ≪≫ b.symm))
  have eq (M : InvertibleSheaf X) : (F.obj M).obj.obj = M.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  exact ⟨eqToIso (eq L).symm ≪≫ e ≪≫ eqToIso (eq _) ≪≫ InvertibleSheaf.trivialObjIsoUnit X⟩

abbrev err (f : Y ⟶ X) : X.Modules :=
  cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)

variable [X.IsCurveOver k] (f : Y ⟶ X) [IsFinite f] [IsModification f]
include k

/-- A line bundle is trivial on the conductor subscheme. Twisting the cokernel
of O_X → f_* O_Y therefore leaves it unchanged up to isomorphism. -/
theorem twist_error (L : InvertibleSheaf X) : Nonempty (L.obj ⊗ err f ≅ err f) := by
  have := Scheme.IsCurveOver.isNoetherian k X
  let i := f.conductor.subschemeι
  have : IsFinite (f.conductor.subscheme ↘ Spec (.of k)) := by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp]
    exact f.isFinite_conductor_subschemeι_comp
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le _
  let G := (Scheme.Modules.pullback i).obj (err f)
  let E := (InvertibleSheaf.toFixedRankOne X).obj L
  have eL : E.obj.obj = L.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  have eq : ((FiniteLocallyFreeSheaf.pullback i).obj E.obj).obj =
      ((InvertibleSheaf.pullback i).obj L).obj := by
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, eL, InvertibleSheaf.pullback_obj_obj]
  obtain ⟨tr⟩ := trivial_on_finite k ((InvertibleSheaf.pullback i).obj L)
  let e : err f ≅ (pushforward i).obj G := f.cokernelUnitToPushforwardIsoPushforward
  rw [← eL]
  exact ⟨whiskerLeftIso E.obj.obj e ≪≫
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i E.obj).app G ≪≫
    (pushforward i).mapIso (whiskerRightIso (eqToIso eq ≪≫ tr) G ≪≫ λ_ G) ≪≫ e.symm⟩

/-- The normalization sequence twisted by L, with the same error term. -/
theorem sequence (L : InvertibleSheaf X) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧ Nonempty (S.X₁ ≅ L.obj) ∧
      Nonempty (S.X₂ ≅ (pushforward f).obj ((InvertibleSheaf.pullback f).obj L).obj) ∧
      Nonempty (S.X₃ ≅ err f) := by
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  let φ := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have : Mono φ := f.mono_unitToPushforwardObjUnit
  let E := (InvertibleSheaf.toFixedRankOne X).obj L
  have eL : E.obj.obj = L.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  have eq : ((FiniteLocallyFreeSheaf.pullback f).obj E.obj).obj =
      ((InvertibleSheaf.pullback f).obj L).obj := by
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, eL, InvertibleSheaf.pullback_obj_obj]
  refine ⟨_, shortExact_map_tensorLeft E.obj.obj (TauCeti.cokernelSequence_shortExact φ),
    ⟨?_⟩, ⟨?_⟩, ?_⟩
  · exact eqToIso (congrArg (E.obj.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm)
      ≪≫ ρ_ E.obj.obj ≪≫ eqToIso eL
  · exact eqToIso (congrArg (fun F ↦ E.obj.obj ⊗ (pushforward f).obj F)
      (TauCeti.SheafOfModules.tensorUnit_eq Y.sheaf).symm) ≪≫
      FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f E.obj ≪≫ (pushforward f).mapIso (eqToIso eq)
  · change Nonempty (E.obj.obj ⊗ err f ≅ err f)
    rw [eL]
    exact twist_error k f L

/-- Vanishing for an arbitrary invertible sheaf on a singular integral proper curve.
Resolve the curve and use the twisted conductor sequence. -/
theorem vanish (L : InvertibleSheaf X) : Subsingleton (Cohomology L.obj 2) := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  let j := X.fromSpecStalk (genericPoint X)
  let ν := j.fromNormalization
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (X ↘ Spec (.of k))
  let _ : j.normalization.Over (Spec (.of k)) := ⟨ν ≫ X ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsRegular j.normalization := Scheme.IsCurveOver.isRegular_normalization k
  have : j.normalization.IsCurveOver k := Scheme.IsCurveOver.of_isModification k ν
  obtain ⟨S, hs, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := sequence k ν L
  let P := (InvertibleSheaf.pullback ν).obj L
  have : Subsingleton (Cohomology P.obj 2) :=
    subsingleton_cohomology_of_two_le_of_isCurveOver k P.obj 2 le_rfl
  have errVan : Subsingleton (Cohomology (err ν) 1) :=
    ν.subsingleton_cohomology_succ_cokernel_unitToPushforwardObjUnit
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le 0
  have v₃ := (cohomologyBaseLinearEquivOfIso k e₃ 1).injective.subsingleton
  have v₂ := ((cohomologyBaseLinearEquivOfIso k e₂ 2).trans
    (ν.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k P.obj 2)).injective.subsingleton
  have := subsingleton_cohomology_X₁ hs 1 2 rfl v₃ v₂
  exact (cohomologyBaseLinearEquivOfIso k e₁ 2).surjective.subsingleton

variable [Y.Over (Spec (.of k))] [IsReduced Y] [f.IsOver (Spec (.of k))]

/-- Twisting by L leaves the additive defect in the Euler characteristic unchanged. -/
theorem euler_change (L : InvertibleSheaf X) :
    eulerCharBelow k Y ((InvertibleSheaf.pullback f).obj L).obj 2 =
      eulerCharBelow k X L.obj 2 + eulerCharBelow k X (err f) 2 := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have : Y.IsCurveOver k := Scheme.IsCurveOver.of_isModification k f
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have : RelativeDimensionLE 1 (Y ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  obtain ⟨S, hs, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := sequence k f L
  let P := (InvertibleSheaf.pullback f).obj L
  let iso (i : ℕ) : Cohomology S.X₂ i ≃ₗ[k] Cohomology P.obj i :=
    (cohomologyBaseLinearEquivOfIso k e₂ i).trans
      (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k P.obj i)
  have fd₁ (i) (hi : i < 2) (_ : 0 < i) : FiniteDimensional k (Cohomology S.X₁ i) :=
    (finiteDimensional_cohomology_congr k e₁ i).mpr
      (L.finiteDimensional_cohomology_of_isIntegral k hi)
  have fd₂ (i) (hi : i < 2) : FiniteDimensional k (Cohomology S.X₂ i) := by
    have := P.finiteDimensional_cohomology_of_isIntegral k hi
    exact Module.Finite.equiv (iso i).symm
  have := vanish k L
  have eq := eulerCharBelow_eq_add k hs 2 fd₁ fd₂
    (cohomologyBaseLinearEquivOfIso k e₁ 2).injective.subsingleton
  rw [eulerCharBelow_congr k e₁, eulerCharBelow_congr k e₃, eulerCharBelow_two,
    (iso 0).finrank_eq, (iso 1).finrank_eq] at eq
  rw [eulerCharBelow_two]
  exact eq

omit [IsFinite f] in
/-- The complement of the isomorphism locus in the source is finite. -/
theorem finite : IsFinite f := by
  have : Y.IsCurveOver k := Scheme.IsCurveOver.of_isModification k f
  have := Scheme.IsCurveOver.isNoetherian k Y
  obtain ⟨U, -, hd, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := f)
  have : Nonempty (f ⁻¹ᵁ U) := hd.nonempty.to_subtype
  have outside := TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := Y) k).le
    (f ⁻¹ᵁ U).isOpen.isClosed_compl
    (not_not.mpr (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (f ⁻¹ᵁ U)))
  suffices LocallyQuasiFinite f from IsFinite.of_isProper_of_locallyQuasiFinite f
  refine locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun x ↦ ?_
  by_cases hx : x ∈ U
  · have small := (f ∣_ U).finite_preimage_singleton ⟨x, hx⟩
    refine (small.image (f ⁻¹ᵁ U).ι).subset fun y hy ↦ ?_
    change f y = x at hy
    let z : (f ⁻¹ᵁ U) := ⟨y, show f y ∈ U from hy.symm ▸ hx⟩
    exact ⟨z, Subtype.ext ((morphismRestrict_base_coe f U z).trans hy), rfl⟩
  · exact outside.subset fun y hy hmem ↦ hx ((show f y = x from hy) ▸ (show f y ∈ U from hmem))

omit [IsFinite f] in
/-- Invariance of Euler degree under finite birational modifications. -/
theorem degree (a : LineBundleClass X) :
    LineBundleClass.eulerDegree k (LineBundleClass.pullback f a) =
      LineBundleClass.eulerDegree k a := by
  have := finite k f
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  have unit := euler_change k f (InvertibleSheaf.trivial X)
  rw [InvertibleSheaf.pullback_obj_obj,
    eulerCharBelow_congr k (InvertibleSheaf.pullbackTrivialObjIso f)] at unit
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
    InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def, euler_change k f L, unit]
  abel

omit [IsFinite f] in
theorem projection {S T : Scheme.{u}} (g : S ⟶ T) (i : Y ⟶ S) (j : X ⟶ T)
    (comm : i ≫ g = f ≫ j) (D : CartierMultiple T) :
    (D.pull g).degree k i = D.degree k j := by
  rw [CartierMultiple.degree, CartierMultiple.degree, CartierMultiple.pull,
    LineBundleClass.intersectionNumber_pullback, comm, LineBundleClass.intersectionNumber_def,
    ← LineBundleClass.pullback_comp, degree k f, LineBundleClass.intersectionNumber_def]

end Surfaces.Red.Modification
