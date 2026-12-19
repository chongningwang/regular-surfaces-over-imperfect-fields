/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Homeomorphism
public import Surfaces.Red.Canonical.Twist
public import Surfaces.Red.Duality.Representing
public import TauCeti.Topology.Sheaves.ClosedEmbedding

/-! # Top-degree duality on the normalization of a finite height-one change -/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Red.Canonical

universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The proof of exactness for a closed immersion only uses the underlying
closed embedding of spaces. This also applies to the normalization map here. -/
theorem acyclic (homeo : IsHomeomorph f) (M : Y.Modules) (q : ℕ) :
    IsZero ((f.higherDirectImage (q + 1)).obj M) := by
  have := (pushforward f).additive_of_preserves_binary_products
  have : (pushforward f).PreservesHomology := by
    apply Functor.preservesHomology_of_map_exact
    intro S hS
    have : (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf Y).PreservesZeroMorphisms :=
      inferInstanceAs (SheafOfModules.toSheaf Y.ringCatSheaf).PreservesZeroMorphisms
    apply (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).reflects_exact_of_faithful
    exact TauCeti.Topology.exact_pushforward_of_isClosedEmbedding f.base
      homeo.isClosedEmbedding _ (hS.map (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf Y))
  exact (pushforward f).isZero_rightDerived_succ M q

/-- Top Serre duality with the same test objects and trace as IsCanonical.
The representing module on a singular surface need not be invertible. -/
@[expose] def TopDual (k : Type u) [Field k] (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
    (R : Y.Modules) : Prop :=
  ∃ tr : Cohomology R 2 →ₗ[k] k, ∀ M : Y.Modules, M.IsFinitePresentation →
    Function.Bijective (fun b : M ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k Y b 2))

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [f.IsOver (Spec (.of k))] [IsFinite f] [IsNoetherian X] {ω : InvertibleSheaf X}

/-- Transport a representing trace through the finite adjunction. -/
theorem trace_of_adjunction {i : ℕ} (homeo : IsHomeomorph f) (can : TraceDuality k X i ω.obj)
    {R : Y.Modules} (t : (pushforward f).obj R ⟶ ω.obj)
    (bij : ∀ M, Function.Bijective (fun b : M ⟶ R ↦ (pushforward f).map b ≫ t)) :
    TraceDuality k Y i R := by
  obtain ⟨tr, ht⟩ := can
  let E (M : Y.Modules) :=
    f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage k M (acyclic f homeo M) i
  let trace := (tr.comp (cohomologyMapBaseLinear k X t i)).comp (E R).symm.toLinearMap
  refine ⟨trace, fun M fin ↦ ?_⟩
  have h := (E M).symm.dualMap.bijective.comp
    ((ht ((pushforward f).obj M) inferInstance).comp (bij M))
  have transfer {A B : Type u} {g h : A → B} (hg : Function.Bijective g)
      (eq : ∀ a, g a = h a) : Function.Bijective h := funext eq ▸ hg
  refine transfer h (fun b ↦ ?_)
  ext x
  have nat : E R (cohomologyMapBaseLinear k X ((pushforward f).map b) i ((E M).symm x)) =
      cohomologyMapBaseLinear k Y b i (E M ((E M).symm x)) :=
    f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage_naturality k b
      (acyclic f homeo M) (acyclic f homeo R) i _
  rw [LinearEquiv.apply_symm_apply] at nat
  change tr (cohomologyMapBaseLinear k X ((pushforward f).map b ≫ t) i ((E M).symm x)) =
    tr (cohomologyMapBaseLinear k X t i ((E R).symm (cohomologyMapBaseLinear k Y b i x)))
  rw [cohomologyMapBaseLinear_comp, LinearMap.comp_apply, ← nat, LinearEquiv.symm_apply_apply]

/-- The counit gives one trace on top cohomology, compatible with every
coefficient map. No coherence assumption on R enters the construction. -/
theorem top_of_adjunction (homeo : IsHomeomorph f) (can : IsCanonical k X ω)
    {R : Y.Modules} (t : (pushforward f).obj R ⟶ ω.obj)
    (bij : ∀ M, Function.Bijective (fun b : M ⟶ R ↦ (pushforward f).map b ≫ t)) :
    TopDual k Y R := by
  exact trace_of_adjunction f (i := 2) homeo can t bij

variable [IsIntegral X] [IsIntegral Y] [IsNoetherian Y] [IsNormalScheme X]
  [IsNormalScheme Y] [IsDominant f] {p : ℕ}

/-- Twist a relative dualizing divisor by the pullback of a representing line bundle. -/
theorem trace_duality {i : ℕ} (hp : 0 < p) (height : ∀ t, Frobenius.HeightOne p (f.stalkMap t).hom)
    (can : TraceDuality k X i ω.obj) (D : SchemeWeilDivisor Y) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
      fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
    FiniteDuality X.functionField D →
      TraceDuality k Y i (D.sheaf ⊗ (Scheme.Modules.pullback f).obj ω.obj) := by
  intro alg dvr dual
  have homeo := height_homeomorph f hp height
  obtain ⟨tr, bij⟩ := relative_adjunction f homeo hp height rfl dual
  obtain ⟨t, h⟩ := twisted_adjunction f ω tr bij
  exact trace_of_adjunction f homeo can t h

/-- The relative divisor from finite duality, twisted by the genuine pullback
of the canonical bundle, represents the dual of top cohomology globally. -/
theorem global_duality (hp : 0 < p) (height : ∀ t, Frobenius.HeightOne p (f.stalkMap t).hom)
    (can : IsCanonical k X ω) (D : SchemeWeilDivisor Y) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
      fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
    FiniteDuality X.functionField D →
      TopDual k Y (D.sheaf ⊗ (Scheme.Modules.pullback f).obj ω.obj) := by
  exact trace_duality f (i := 2) hp height can D

end Surfaces.Red.Canonical
