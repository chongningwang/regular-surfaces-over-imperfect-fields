/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteCoherence
public import Surfaces.Eff.DualizingAt
public import Surfaces.Eff.CanonicalUnique
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine

/-! # Finite duality with chosen cohomological traces -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open Scheme.Modules Opposite
namespace Surfaces.Eff.FiniteDuality
universe u
variable {X Y : Scheme.{u}}

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  {n : ℕ} {W : X.Modules} {R S : Y.Modules}

/-- The representing property of a specified trace in degree n. -/
def IsTrace (tr : Cohomology W n →ₗ[k] k) : Prop :=
  ∀ M : X.Modules, M.IsFinitePresentation →
    Function.Bijective (fun b : M ⟶ W ↦ tr.comp (cohomologyMapBaseLinear k X b n))

variable (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsFinite f]

abbrev leray (k : Type u) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [f.IsOver (Spec (.of k))] (M : Y.Modules) [M.IsQuasicoherent] (n : ℕ) :=
  f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage k M
    (f.isZero_higherDirectImage_succ_of_isAffineHom M) n

/-- Trace upstairs obtained by applying the counit on cohomology, then the base trace. -/
def inducedTrace [R.IsQuasicoherent] (t : (pushforward f).obj R ⟶ W)
    (tr : Cohomology W n →ₗ[k] k) : Cohomology R n →ₗ[k] k :=
  (tr.comp (cohomologyMapBaseLinear k X t n)).comp (leray f k R n).symm.toLinearMap

theorem inducedTrace_natural [R.IsQuasicoherent] [S.IsQuasicoherent]
    (t : (pushforward f).obj R ⟶ W) (tr : Cohomology W n →ₗ[k] k) (b : S ⟶ R) :
    inducedTrace f ((pushforward f).map b ≫ t) tr =
      (inducedTrace f t tr).comp (cohomologyMapBaseLinear k Y b n) := by
  ext x
  have nat : leray f k R n
      (cohomologyMapBaseLinear k X ((pushforward f).map b) n ((leray f k S n).symm x)) =
      cohomologyMapBaseLinear k Y b n (leray f k S n ((leray f k S n).symm x)) :=
    f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage_naturality k b
      (f.isZero_higherDirectImage_succ_of_isAffineHom S)
      (f.isZero_higherDirectImage_succ_of_isAffineHom R) n _
  rw [LinearEquiv.apply_symm_apply] at nat
  simp only [inducedTrace, LinearMap.comp_apply, LinearEquiv.coe_coe,
    cohomologyMapBaseLinear_comp, ← nat, LinearEquiv.symm_apply_apply]

/-- The projection identity for multiplication by global functions on the base. -/
theorem inducedTrace_smul [R.IsQuasicoherent] (t : (pushforward f).obj R ⟶ W)
    (tr : Cohomology W n →ₗ[k] k) (a : Γ(X, ⊤)) (x : Cohomology R n) :
    inducedTrace f t tr (f.appTop a • x) =
      tr (a • cohomologyMapBaseLinear k X t n ((leray f k R n).symm x)) := by
  obtain ⟨z, rfl⟩ := (leray f k R n).surjective x
  have e : leray f k R n (a • z) = f.appTop a • leray f k R n z := by
    simp only [leray,
      Scheme.Hom.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage_apply]
    exact f.cohomologyPushforwardIsoOfIsZeroHigherDirectImage_hom_smul R
      (f.isZero_higherDirectImage_succ_of_isAffineHom R) n a z
  rw [← e]
  simp only [inducedTrace, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  simp only [cohomologyMapBaseLinear_apply, ← cohomologyMapLinear_apply]
  exact congrArg tr ((cohomologyMapLinear t n).map_smul a z)

variable [IsLocallyNoetherian X]

theorem inducedTrace_represents [R.IsFinitePresentation] (t : (pushforward f).obj R ⟶ W)
    (bij : ∀ (M : Y.Modules) [M.IsFinitePresentation],
      Function.Bijective (fun b : M ⟶ R ↦ (pushforward f).map b ≫ t))
    {tr : Cohomology W n →ₗ[k] k} (ht : IsTrace tr) : IsTrace (inducedTrace f t tr) := by
  intro M fin
  have h := (leray f k M n).symm.dualMap.bijective.comp
    ((ht ((pushforward f).obj M) inferInstance).comp (bij M))
  have transfer {A B : Type u} {g h : A → B} (hg : Function.Bijective g)
      (eq : ∀ a, g a = h a) : Function.Bijective h := funext eq ▸ hg
  exact transfer h (inducedTrace_natural f t tr)

variable [QuasiSeparatedSpace Y] (D : Cover X) [W.IsFinitePresentation]

/-- The finite dual represents the top cohomology dual via the specified trace. -/
theorem dual_trace {tr : Cohomology W n →ₗ[k] k} (ht : IsTrace tr) :
    IsTrace (inducedTrace f (counit f W D) tr) := by
  have := dual_fp f W D
  exact inducedTrace_represents f _ (fun M _ ↦ bijective f W D M) ht

theorem dualizing (h : DualizingAt k X n W) : DualizingAt k Y n (dual f W D) := by
  obtain ⟨tr, ht⟩ := h
  exact ⟨inducedTrace f (counit f W D) tr, dual_trace f D (tr := tr) ht⟩

/-- Proposition 3.1 with both traces fixed. The comparison goes from the
chosen dualizing module upstairs to the finite dual of the module downstairs. -/
theorem canonical_iso_unique [R.IsFinitePresentation]
    {tr : Cohomology W n →ₗ[k] k} {r : Cohomology R n →ₗ[k] k}
    (ht : IsTrace tr) (hr : IsTrace r) :
    ∃! e : R ≅ dual f W D,
      (inducedTrace f (counit f W D) tr).comp (cohomologyMapBaseLinear k Y e.hom n) = r := by
  have := dual_fp f W D
  exact trace_iso_unique r _ hr (dual_trace f D ht)

variable [R.IsFinitePresentation] {tr : Cohomology W n →ₗ[k] k}
  {r : Cohomology R n →ₗ[k] k} (ht : IsTrace tr) (hr : IsTrace r)

/-- The trace-normalized identification of the specified dualizing sheaf. -/
def canonicalIso (ht : IsTrace tr) (hr : IsTrace r) : R ≅ dual f W D :=
  (canonical_iso_unique f D ht hr).exists.choose

/-- Trace on the chosen canonical sheaves, obtained by transporting the counit. -/
def canonicalTrace (ht : IsTrace tr) (hr : IsTrace r) : (pushforward f).obj R ⟶ W :=
  (pushforward f).map (canonicalIso f D ht hr).hom ≫ counit f W D

theorem canonicalTrace_spec (ht : IsTrace tr) (hr : IsTrace r) :
    inducedTrace f (canonicalTrace f D ht hr) tr = r := by
  rw [canonicalTrace, inducedTrace_natural]
  exact (canonical_iso_unique f D ht hr).exists.choose_spec

/-- Trace normalization determines the sheaf morphism independently of the cover. -/
theorem canonicalTrace_unique (ht : IsTrace tr) (hr : IsTrace r)
    (t : (pushforward f).obj R ⟶ W) (h : inducedTrace f t tr = r) :
    t = canonicalTrace f D ht hr := by
  apply (ht ((pushforward f).obj R) inferInstance).1
  ext x
  have e := LinearMap.congr_fun (h.trans (canonicalTrace_spec f D ht hr).symm)
    (leray f k R n x)
  simpa only [inducedTrace, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using e

end Surfaces.Eff.FiniteDuality
