/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RationalPersistence
public import Surfaces.Eff.DualizingAt
public import Surfaces.Eff.ResolutionExcision
public import Surfaces.Eff.ResolutionVanishing
import all Surfaces.Eff.DirectImageEdge
import all Surfaces.Eff.TraceExcision

/-! # Top cohomology and trace lift for modifications of rational surfaces -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red
open MonoidalCategory

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  [X.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [IsIntegral X] [IsIntegral Y] [IsNormalScheme X] [IsNormalScheme Y]
  (f : X ⟶ Y) [IsModification f] (amp : HasAmpleLine X) (dim : topologicalKrullDim Y = 2)
  (rat : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme)

include k amp dim rat

omit [IsNormalScheme Y] in
theorem rational_pullback_one (M : Y.Modules) [M.IsFinitePresentation]
    (U : Y.Opens) (aff : IsAffineOpen U) :
    Subsingleton (cohomologyOn ((pullback f).obj M) 1 (f ⁻¹ᵁ U)) := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  by_cases hu : Nonempty U
  · obtain ⟨_, _, q, _, _⟩ := amp.finite_map (k := k)
    have dx := ((IsModification.birational f).topologicalKrullDim_eq_of_locallyOfFiniteType
      (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))).trans dim
    let V := f ⁻¹ᵁ U
    let P := (pullback f).obj M
    have h := rational_pullback (isPullback_morphismRestrict f U).flip (rat U aff)
    have van : Subsingleton (Cohomology ((unit X).restrict V.ι) 1) :=
      @Equiv.subsingleton _ _
        ((cohomologyFunctor _ 1).mapIso (restrictUnitIso V.ι)).addCommGroupIsoToAddEquiv.toEquiv h
    have v := ResolutionApproximation.on_preimage k f (unit X) M U aff van
      (fun K _ ↦ ResolutionDimensionOne.modification_vanishing dx q f U aff K 0)
    let e := cohomologyOnOpensRangeIso V.ι P 1 ≪≫
      (cohomologyFunctor _ 1).mapIso ((restrictFunctor V.ι).mapIso (λ_ P).symm) ≪≫
      (cohomologyOnOpensRangeIso V.ι (unit X ⊗ P) 1).symm
    rw [Scheme.Opens.opensRange_ι] at e
    exact @Equiv.subsingleton _ _ e.addCommGroupIsoToAddEquiv.toEquiv v
  have : IsEmpty (f ⁻¹ᵁ U).toScheme := ⟨fun x ↦ hu ⟨⟨f x.val, x.property⟩⟩⟩
  exact subsingleton_cohomologyOn_succ_of_isAffineOpen _ (show IsAffineOpen (f ⁻¹ᵁ U) from
    inferInstanceAs (IsAffine (f ⁻¹ᵁ U).toScheme)) 0

theorem rational_pullback_two (M : Y.Modules) [M.IsFinitePresentation] :
    Function.Injective (f.cohomologyPullback M 2) := by
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  obtain ⟨fin, pts⟩ := noniso_finite (k := k) f dim
  let b := (pullbackPushforwardAdjunction f).unit.app M
  have inj : Function.Injective (cohomologyMap b 2) := by
    apply ProperExcision.injective_two (U := f.isoLocus)
    · apply isIso_restrictFunctor_map_of_isIso_app
      intro V hv
      have := f.le_isoLocus_iff.mp hv
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      have eq := Modification.bijective_sections f M V
      simpa only [b, Function.Bijective, Function.Injective, Function.Surjective,
        Scheme.Hom.pullbackSections_apply] using! eq
    intro S sub
    rw [← Set.biUnion_of_singleton S]
    exact (fin.subset sub).isClosed_biUnion (fun y hy ↦ pts y (sub hy))
  have edge : ProperExcision.EdgeInjective f ((pullback f).obj M) :=
    ProperExcision.edge_of_vanishing f _ (rational_pullback_one (k := k) f amp dim rat M)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact inj ((ProperExcision.edge_zero f edge b x hx).trans (map_zero _).symm)

/-- Lift the prescribed trace through pullback and represent the lifted
functional by the dualizing sheaf of the modifying surface. -/
theorem rational_trace_lift [f.IsOver (Spec (.of k))] (M : Y.Modules)
    [M.IsFinitePresentation] {N : X.Modules} (dual : DualizingAt k X 2 N)
    (d : Cohomology M 2 →ₗ[k] k) :
    ∃ (t : Cohomology N 2 →ₗ[k] k) (a : (pullback f).obj M ⟶ N),
      (∀ P : X.Modules, P.IsFinitePresentation →
        Function.Bijective (fun b : P ⟶ N ↦ t.comp (cohomologyMapBaseLinear k X b 2))) ∧
      ∀ x, t (cohomologyMap a 2 (f.cohomologyPullback M 2 x)) = d x := by
  obtain ⟨t, ht⟩ := dual
  let l := ProperExcision.pull f (HomIsOver.comp_over (S := Spec (.of k))) M
  have inj : Function.Injective l := rational_pullback_two (k := k) f amp dim rat M
  obtain ⟨g, hg⟩ := ProperExcision.extend_trace l d (by
    rw [LinearMap.ker_eq_bot.mpr inj]
    exact bot_le)
  obtain ⟨a, ha⟩ := (ht ((pullback f).obj M) inferInstance).surjective g
  refine ⟨t, a, ht, fun x ↦ ?_⟩
  change t.comp (cohomologyMapBaseLinear k X a 2) = g at ha
  rw [← ha] at hg
  have e := DFunLike.congr_fun hg x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_cohomologyMapBaseLinear] at e
  exact e

end Surfaces.Eff
