/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CoherentImage
public import Surfaces.Eff.CanonicalOpen
public import Surfaces.Eff.WeilInjection
public import Surfaces.Red.Duality.Representing
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-! # Comparing representing traces on the common open

The cohomological input concerns only the kernel of pullback.
Trace duality gives surjectivity on the common open. Injectivity follows
from the rational description of the two divisorial sheaves.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

/-- Degree-two excision for a resolution. After changing the coefficients by
a map which is invertible on the common open, the induced map on the
kernel of cohomological pullback vanishes. -/
@[expose] def ProperExcision (k : Type u) [Field k] : Prop :=
  ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsNormalScheme Y] [IsIntegral Y]
    [IsNoetherian Y] [IsProper (Y ↘ Spec (.of k))]
    (A : Desingularization (Y ↘ Spec (.of k))) (M : Y.Modules), M.IsFinitePresentation →
    ∃ (N : Y.Modules) (_ : N.IsFinitePresentation) (a : N ⟶ M),
      IsIso ((restrictFunctor A.σ.isoLocus.ι).map a) ∧
      ∀ x, A.σ.cohomologyPullback N 2 x = 0 → cohomologyMap a 2 x = 0

namespace ProperExcision

variable {k : Type u} [Field k]

private theorem extend_trace {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (p : V →ₗ[k] W) (l : V →ₗ[k] k)
    (h : LinearMap.ker p ≤ LinearMap.ker l) : ∃ g : W →ₗ[k] k, g.comp p = l := by
  let b := (p.ker.liftQ l h).comp p.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := b.exists_extend
  refine ⟨g, LinearMap.ext fun x ↦ ?_⟩
  change g.comp p.range.subtype (⟨p x, LinearMap.mem_range_self _ _⟩ : p.range) = l x
  rw [hg]
  unfold b
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

variable {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

private noncomputable def pull (f : X ⟶ Y) (base : f ≫ Y ↘ Spec (.of k) = X ↘ Spec (.of k))
    (M : Y.Modules) : Cohomology M 2 →ₗ[k] Cohomology ((pullback f).obj M) 2 where
  toFun := f.cohomologyPullback M 2
  map_add' := map_add _
  map_smul' r x := by
    rw [RingHom.id_apply, base_smul_cohomology, base_smul_cohomology,
      f.cohomologyPullback_smul, baseRingToGlobalSections_apply,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, base, baseRingToGlobalSections_apply]

/-- The comparison is obtained by applying the downstairs trace pairing to
the composite of pullback, counit and upstairs trace. -/
private theorem comparison (f : X ⟶ Y) (base : f ≫ Y ↘ Spec (.of k) = X ↘ Spec (.of k))
    {W : X.Modules} {R : Y.Modules} (fin : ((pushforward f).obj W).IsFinitePresentation)
    (t : Cohomology W 2 →ₗ[k] k) (d : Cohomology R 2 →ₗ[k] k)
    (hd : ∀ M : Y.Modules, M.IsFinitePresentation →
      Function.Bijective (fun b : M ⟶ R ↦ d.comp (cohomologyMapBaseLinear k Y b 2))) :
    ∃ φ : (pushforward f).obj W ⟶ R, ∀ (M : Y.Modules) (b : M ⟶ (pushforward f).obj W),
      d.comp (cohomologyMapBaseLinear k Y (b ≫ φ) 2) =
        (t.comp (cohomologyMapBaseLinear k X
          (((pullbackPushforwardAdjunction f).homEquiv M W).symm b) 2)).comp (pull f base M) := by
  let T := (pushforward f).obj W
  let ε := (pullbackPushforwardAdjunction f).counit.app W
  obtain ⟨φ, eq⟩ := (hd T fin).surjective
    ((t.comp (cohomologyMapBaseLinear k X ε 2)).comp (pull f base T))
  change d.comp (cohomologyMapBaseLinear k Y φ 2) = _ at eq
  refine ⟨φ, fun M b ↦ ?_⟩
  rw [cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc, eq,
    Adjunction.homEquiv_counit, cohomologyMapBaseLinear_comp]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, coe_cohomologyMapBaseLinear]
  exact congrArg (fun y ↦ t (cohomologyMap ε 2 y)) (f.cohomologyPullback_cohomologyMap b 2 x)

/-- The trace comparison is surjective where the resolution is an isomorphism. -/
theorem trace_epi (exc : ProperExcision k) [IsNormalScheme Y] [IsIntegral Y]
    [IsNoetherian Y] [IsProper (Y ↘ Spec (.of k))]
    (A : Desingularization (Y ↘ Spec (.of k))) {R : Y.Modules} [R.IsFinitePresentation]
    {W : A.Y.Modules} [W.IsFinitePresentation]
    (dual : TraceDuality k Y 2 R) (can : TraceDuality k A.Y 2 W) :
    ∃ φ : (pushforward A.σ).obj W ⟶ R, Epi ((restrictFunctor A.σ.isoLocus.ι).map φ) := by
  obtain ⟨d, hd⟩ := dual
  obtain ⟨t, ht⟩ := can
  let T := (pushforward A.σ).obj W
  let F := restrictFunctor A.σ.isoLocus.ι
  let adj := pullbackPushforwardAdjunction A.σ
  have fin : T.IsFinitePresentation := coherent_surface_image A.regular A.σ A.comm W
  obtain ⟨φ, eq⟩ := comparison A.σ A.comm fin t d hd
  refine ⟨φ, ?_⟩
  obtain ⟨N, hn, a, iso, ker⟩ := exc A R inferInstance
  obtain ⟨g, hg⟩ := extend_trace (pull A.σ A.comm N)
    (d.comp (cohomologyMapBaseLinear k Y a 2)) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, coe_cohomologyMapBaseLinear]
      rw [ker x hx, map_zero])
  obtain ⟨b, hb⟩ := (ht ((Scheme.Modules.pullback A.σ).obj N) inferInstance).surjective g
  let l := adj.homEquiv N W b
  have fac : l ≫ φ = a := by
    apply (hd N hn).injective
    change d.comp (cohomologyMapBaseLinear k Y (l ≫ φ) 2) = _
    rw [eq, show (adj.homEquiv N W).symm l = b from Equiv.symm_apply_apply _ _]
    change t.comp (cohomologyMapBaseLinear k A.Y b 2) = g at hb
    rw [hb]
    exact hg
  exact epi_of_epi_fac (show F.map l ≫ F.map φ = F.map a by rw [← F.map_comp, fac])

open TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

/-- Duality on the common open follows from the kernel condition alone. -/
theorem openDuality (exc : ProperExcision k) : OpenDuality k := by
  intro Y _ _ _ _ _ A D Ω int dvr dual can
  have := WeilCoherence.coherent D
  obtain ⟨φ, epi⟩ := trace_epi exc A (R := D.sheaf) (W := Ω.obj) dual can
  have := A.regular.proper
  have := A.regular.regularScheme
  have := isNoetherian_of_finiteType (A.Y ↘ Spec (.of k))
  have (i : CodimensionOnePoint A.Y) : IsDiscreteValuationRing (A.Y.presheaf.stalk (i : A.Y)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨Q, rep⟩ := toLineBundleClass_surjective (mk Ω)
  obtain ⟨iso⟩ := toLineBundleClass_eq_mk_iff.mp rep
  let e := (pushforward A.σ).mapIso ((Canonical.Normal.sheafIsoToWeilDivisor Q).symm ≪≫ iso)
  have ne := WeilCoherence.nonzero_of_epi A.σ φ epi
  have mono : Mono (e.hom ≫ φ) := WeilCoherence.mono_of_nonzero A.σ (e.hom ≫ φ) (by
    intro zero
    exact ne ((cancel_epi e.hom).mp (zero.trans Limits.comp_zero.symm)))
  have : Mono φ := by
    rw [← e.inv_hom_id_assoc φ]
    infer_instance
  let F := restrictFunctor A.σ.isoLocus.ι
  have := isIso_of_mono_of_epi (F.map φ)
  exact ⟨(asIso (F.map φ)).symm⟩

end ProperExcision
end Surfaces.Eff
