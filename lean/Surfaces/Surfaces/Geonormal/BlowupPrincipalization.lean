/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.GeneralPair
public import TauCeti.AlgebraicGeometry.PuncturedSpectrum.Sections
import TauCeti.RingTheory.CohenMacaulay.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents
import all Surfaces.Geonormal.GeneralPair
import all Surfaces.Geonormal.RankOneGeneration
import all Surfaces.Geonormal.RankOneGenus

/-! # Principalizing the slice ideal on a normal surface over its blowup -/

public section
noncomputable section
namespace Surfaces.Geonormal.Taylor

open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry Scheme.Modules

universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] {W : Scheme.{u}}

/-- The center on the affine base determined by the slice ideal. -/
def sliceCenter (J : Ideal R) : (Spec (.of R)).IdealSheafData :=
  ofIdealTop (J.map (Scheme.ΓSpecIso (.of R)).inv.hom)

/-- The structural map determined by the global functions. -/
def functionsProjection (f : R →+* Γ(W, ⊤)) : W ⟶ Spec (.of R) :=
  W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)

theorem sliceCenter_comap (J : Ideal R) (f : R →+* Γ(W, ⊤)) :
    (sliceCenter J).comap (functionsProjection f) = transformed f J := by
  have e : (Scheme.ΓSpecIso (.of R)).inv ≫ (functionsProjection f).appTop =
      CommRingCat.ofHom f := by
    rw [functionsProjection, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [sliceCenter, comap_ofIdealTop, Ideal.map_map, transformed]
  exact congrArg (fun h : R →+* Γ(W, ⊤) ↦ ofIdealTop (J.map h))
    (congrArg CommRingCat.Hom.hom e)

/-- A normal integral scheme over the blowup principalizes the ideal as soon
as a member of the ideal survives at its generic point. -/
theorem charts_of_blowup [IsIntegral W] [IsNormalScheme W] {J : Ideal R}
    (ne : J ≠ ⊥) (f : R →+* Γ(W, ⊤)) (inj : Function.Injective f)
    (q : W ⟶ (sliceCenter J).blowup)
    (fac : q ≫ (sliceCenter J).blowupToBase = functionsProjection f) :
    NormalCharts (transformed f J) := by
  let I := sliceCenter J
  have eq : (I.comap I.blowupToBase).comap q = transformed f J := by
    rw [← comap_comp, fac, sliceCenter_comap]
  have away : q (genericPoint W) ∉ (I.comap I.blowupToBase).support := by
    obtain ⟨a, ha, hn⟩ := (Submodule.ne_bot_iff J).mp ne
    have hn' : f a ≠ 0 := by rwa [map_ne_zero_iff _ inj]
    have avoid := TauCeti.AlgebraicGeometry.Scheme.genericPoint_notMem_zeroLocus hn'
    intro hit
    have h : genericPoint W ∈ ((I.comap I.blowupToBase).comap q).support := by
      rw [support_comap]
      exact hit
    rw [eq, transformed, ← SetLike.mem_coe, coe_support_ofIdealTop] at h
    exact avoid (W.zeroLocus_mono (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem f ha)) h)
  have cartier := I.isEffectiveCartier_comap_blowupToBase.comap_of_isIntegral q away
  rw [eq, isEffectiveCartier_iff] at cartier
  intro x
  obtain ⟨U, hx, a, _, ha⟩ := cartier x
  have : Nonempty U.val := ⟨⟨x, hx⟩⟩
  have dom := IsIntegral.component_integral U.val
  exact ⟨U, hx, dom, IsNormalScheme.isIntegrallyClosed_of_isAffineOpen U.prop, a, ha⟩

open TauCeti.IsLocalRing

/-- The pullback on global functions from the affine base. -/
def basePull (p : W ⟶ Spec (.of R)) : R →+* Γ(W, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom

theorem functionsProjection_basePull (p : W ⟶ Spec (.of R)) :
    functionsProjection (basePull p) = p := by
  change W.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop) = p
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

variable [IsLocalRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

/-- Hartogs extension recovers the global functions on a model with a dense
section over the punctured spectrum. -/
theorem basePull_bijective [IsIntegral W] (dim : ringKrullDim R = 2)
    (p : W ⟶ Spec (.of R)) (s : (puncturedSpectrum R).toScheme ⟶ W)
    [IsDominant s] (sec : s ≫ p = (puncturedSpectrum R).ι) :
    Function.Bijective (basePull p) := by
  have nonempty : Nonempty (puncturedSpectrum R) :=
    (nonempty_puncturedSpectrum_iff R).mpr (by rw [dim]; norm_num)
  have iso := isIso_appTop_ι_puncturedSpectrum R
    (IsLocalRing.two_le_depth_of_isIntegrallyClosed dim.ge)
  have inj : Function.Injective s.appTop := by
    have h := s.appLE_injective_of_isDominant ⊤ (s ⁻¹ᵁ ⊤) le_rfl
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h
  have bij := ConcreteCategory.bijective_of_isIso (puncturedSpectrum R).ι.appTop
  rw [← sec, Scheme.Hom.comp_appTop] at bij
  have bp : Function.Bijective p.appTop := by
    refine ⟨fun _ _ e ↦ bij.1 (congrArg s.appTop e), fun z ↦ ?_⟩
    obtain ⟨a, ha⟩ := bij.2 (s.appTop z)
    exact ⟨a, inj ha⟩
  exact bp.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)

/-- A normal surface proper over the blowup, with a dense section over the
punctured base and prescribed first cohomology. -/
structure BlowupModel (K : Type u) [Field K] {R : Type u} [CommRing R] [Algebra K R]
    [IsLocalRing R] (J : Ideal R) (g : ℕ) where
  W : Scheme.{u}
  overK : W.Over (Spec (.of K))
  integral : IsIntegral W
  normal : IsNormalScheme W
  dim : topologicalKrullDim W ≤ 2
  q : W ⟶ (sliceCenter J).blowup
  proper : IsProper q
  base : let _ := overK
         W ↘ Spec (.of K) = (q ≫ (sliceCenter J).blowupToBase) ≫
           Spec.map (CommRingCat.ofHom (algebraMap K R))
  s : (puncturedSpectrum R).toScheme ⟶ W
  dominant : IsDominant s
  sec : s ≫ (q ≫ (sliceCenter J).blowupToBase) = (puncturedSpectrum R).ι
  finite : let _ := overK; Module.Finite K (Cohomology (unit W) 1)
  genus : let _ := overK; Module.finrank K (Cohomology (unit W) 1) = g

variable {J : Ideal R} {g : ℕ}

/-- Pullback identifies the base field actions on both sides of Hartogs extension. -/
def BlowupModel.functions (M : BlowupModel K J g) (dim : ringKrullDim R = 2) :
    let _ := M.overK; GlobalFunctions K R M.W := by
  let _ := M.overK
  have := M.integral
  have := M.dominant
  let p := M.q ≫ (sliceCenter J).blowupToBase
  let e := RingEquiv.ofBijective (basePull p) (basePull_bijective dim p M.s M.sec)
  refine ⟨e.symm, fun a ↦ e.symm_apply_eq.mpr ?_⟩
  have eq : (Scheme.ΓSpecIso (.of K)).inv ≫ (M.W ↘ Spec (.of K)).appTop =
      CommRingCat.ofHom (algebraMap K R) ≫ (Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop := by
    rw [M.base, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  exact congr($eq a)

/-- The blowup and Hartogs arguments supply all principalization data. -/
theorem BlowupModel.principalization (M : BlowupModel K J g) (dim : ringKrullDim R = 2)
    (ne : J ≠ ⊥) :
    ∃ P : Principalization K J g, IsIntegral P.W ∧ IsProper P.projection ∧
      topologicalKrullDim P.W ≤ 2 := by
  let _ := M.overK
  have := M.integral
  have := M.normal
  have := M.proper
  let p := M.q ≫ (sliceCenter J).blowupToBase
  let G := M.functions dim
  have fac : p = functionsProjection G.e.symm.toRingHom :=
    (functionsProjection_basePull p).symm
  have charts := charts_of_blowup ne G.e.symm.toRingHom G.e.symm.injective M.q fac
  let P : Principalization K J g := ⟨M.W, M.overK, G, charts, M.finite, M.genus⟩
  refine ⟨P, M.integral, ?_, M.dim⟩
  change IsProper (functionsProjection G.e.symm.toRingHom)
  rw [← fac]
  unfold p
  infer_instance

/-- The resolution input on the slice ideals of Theorem 8.3. -/
def SurfaceBlowupModels (K R : Type u) [Field K] [CommRing R] [Algebra K R]
    [IsLocalRing R] (c n g : ℕ) : Prop :=
  ∀ S : Slice K R (Fin (c + 1)) n, S.J.radical = IsLocalRing.maximalIdeal R →
    Nonempty (BlowupModel K S.J g)

theorem SurfaceBlowupModels.principalizations {c n : ℕ}
    (models : SurfaceBlowupModels K R c n g) (dim : ringKrullDim R = 2) :
    SurfacePrincipalizations K R c n g := by
  intro S rad
  obtain ⟨M⟩ := models S rad
  exact M.principalization dim S.nonzero

end Surfaces.Geonormal.Taylor
