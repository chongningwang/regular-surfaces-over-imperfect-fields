/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! # A dimension bound for birational models of a local surface -/

public section
noncomputable section
namespace Surfaces.Geonormal.Taylor

open Algebra Polynomial

private lemma cancel_dim {a b : WithBot ℕ∞} (h : a + 1 ≤ b + 1) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | coe a =>
    cases b with
    | bot => simp at h
    | coe b =>
      rw [← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
      exact WithBot.coe_le_coe.mpr ((ENat.add_le_add_iff_right (by simp)).mp h)

variable {R B : Type*} [CommRing R] [CommRing B] [IsDomain R] [IsDomain B]
  [IsNoetherianRing R] [Algebra R B]

omit [IsDomain B] in
/-- An algebraic generator imposes a nonzero equation in the polynomial ring. -/
private theorem dim_singleton (x : B) (hx : IsAlgebraic R x) :
    ringKrullDim (Algebra.adjoin R {x}) ≤ ringKrullDim R := by
  refine le_trans (le_of_eq (congrArg (fun S : Subalgebra R B ↦ ringKrullDim S)
    (Algebra.adjoin_singleton_eq_range_aeval R x))) ?_
  obtain ⟨p, hp, h⟩ := hx
  apply cancel_dim
  conv_rhs => rw [← Polynomial.ringKrullDim_of_isNoetherianRing]
  exact ringKrullDim_succ_le_of_surjective (aeval x).rangeRestrict.toRingHom
    (aeval x).rangeRestrict_surjective (mem_nonZeroDivisors_iff_ne_zero.mpr hp) (Subtype.ext h)

omit [IsDomain R] in
/-- A finite type domain algebraic over a Noetherian domain has no larger dimension. -/
theorem dim_of_algebraic_finite_type (inj : Function.Injective (algebraMap R B))
    [Algebra.FiniteType R B] [Algebra.IsAlgebraic R B] : ringKrullDim B ≤ ringKrullDim R := by
  classical
  have bound (s : Finset B) : ringKrullDim (Algebra.adjoin R (s : Set B)) ≤ ringKrullDim R := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Algebra.adjoin_empty,
        ringKrullDim_eq_of_ringEquiv (Algebra.botEquivOfInjective inj).toRingEquiv]
    | @insert x s _ ih =>
      let A := Algebra.adjoin R (s : Set B)
      have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
      have hi : Function.Injective (algebraMap R A) := fun _ _ e ↦ inj (congrArg Subtype.val e)
      have alg : IsAlgebraic A x := (Algebra.IsAlgebraic.isAlgebraic x).extendScalars hi
      rw [Finset.coe_insert, ← Set.singleton_union, Set.union_comm,
        Algebra.adjoin_union_eq_adjoin_adjoin]
      exact (dim_singleton x alg).trans ih
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := B)
  have h := bound s
  rw [hs, ringKrullDim_eq_of_ringEquiv (Subalgebra.topEquiv (R := R) (A := B)).toRingEquiv] at h
  exact h

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u
variable {X Y : Scheme.{u}}

/-- A birational map to an integral affine scheme embeds the global functions of
the source into the fraction field of the target. -/
theorem dim_global_of_birational [IsIntegral X] [IsIntegral Y] [IsAffine Y] [IsAffine X]
    [IsNoetherianRing Γ(Y, ⊤)] (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDominant f]
    [IsIso f.functionFieldMap] : ringKrullDim Γ(X, ⊤) ≤ ringKrullDim Γ(Y, ⊤) := by
  let := f.appTop.hom.toAlgebra
  have ft : Algebra.FiniteType Γ(Y, ⊤) Γ(X, ⊤) := by
    have h := f.finiteType_appLE (isAffineOpen_top Y) (isAffineOpen_top X) le_rfl
    rw [show f.appLE ⊤ ⊤ le_rfl = f.appTop from Scheme.Hom.appLE_eq_app f (U := ⊤)] at h
    exact h
  have fr := functionField_isFractionRing_of_isAffineOpen Y ⊤ (isAffineOpen_top Y)
  let g := X.germToFunctionField ⊤ ≫ inv f.functionFieldMap
  have hg : Function.Injective g :=
    (ConcreteCategory.bijective_of_isIso (inv f.functionFieldMap)).1.comp
      (X.germToFunctionField_injective ⊤)
  have comp : f.appTop ≫ g = Y.germToFunctionField ⊤ := by
    rw [← cancel_mono f.functionFieldMap, Category.assoc, show
      g ≫ f.functionFieldMap = X.germToFunctionField ⊤ by simp [g]]
    exact (f.germToFunctionField_functionFieldMap ⊤).symm
  let φ : Γ(X, ⊤) →ₐ[Γ(Y, ⊤)] Y.functionField :=
    { g.hom with commutes' := fun a ↦ congr($comp a) }
  have alg : Algebra.IsAlgebraic Γ(Y, ⊤) Y.functionField :=
    ⟨fun a ↦ (IsFractionRing.isAlgebraic_iff Γ(Y, ⊤) Y.functionField Y.functionField).mpr
      (Algebra.IsAlgebraic.isAlgebraic a)⟩
  have := Algebra.IsAlgebraic.of_injective φ hg
  apply dim_of_algebraic_finite_type
  intro a b h
  apply Y.germToFunctionField_injective ⊤
  rw [← comp]
  exact congrArg g h

/-- A finite type birational model over a two-dimensional affine domain has
dimension at most two, even when the base is only locally given by a stalk. -/
theorem dim_birational_surface {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegral X] (p : X ⟶ Spec (.of A)) [LocallyOfFiniteType p]
    [IsDominant p] [IsIso p.functionFieldMap] (dim : ringKrullDim A = 2) :
    topologicalKrullDim X ≤ 2 := by
  let e := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  have noeth := isNoetherianRing_of_ringEquiv A e.symm
  rw [topologicalKrullDim_eq_iSup_openCover X.affineOpenCover.openCover]
  apply iSup_le
  intro i
  let V := X.affineOpenCover.openCover.X i
  let j : V ⟶ X := X.affineOpenCover.openCover.f i
  change topologicalKrullDim V ≤ 2
  cases isEmpty_or_nonempty V with
  | inl empty =>
    exact (topologicalKrullDim_zero_of_discreteTopology _).trans (by norm_num)
  | inr ne =>
    have integral := isIntegral_of_isOpenImmersion j
    have aff : IsAffine V := inferInstanceAs (IsAffine (Spec (X.affineOpenCover.X i)))
    have iso : IsIso (j ≫ p).functionFieldMap := by
      rw [Scheme.Hom.functionFieldMap_comp]
      infer_instance
    rw [V.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).le.trans
      ((dim_global_of_birational (j ≫ p)).trans ((ringKrullDim_eq_of_ringEquiv e).trans dim).le)

/-- A section which is an open immersion over a nonempty open of the base
identifies the function fields. -/
theorem dim_of_open_section {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegral X] (p : X ⟶ Spec (.of A)) [IsProper p]
    (U : (Spec (.of A)).Opens) [Nonempty U] (s : U.toScheme ⟶ X) [IsOpenImmersion s]
    (sec : s ≫ p = U.ι) (dim : ringKrullDim A = 2) : topologicalKrullDim X = 2 := by
  have dom : IsDominant (s ≫ p) := by rw [sec]; infer_instance
  have := IsDominant.of_comp s p
  have iso : IsIso (p.functionFieldMap ≫ s.functionFieldMap) := by
    rw [← Scheme.Hom.functionFieldMap_comp]
    have : IsOpenImmersion (s ≫ p) := by rw [sec]; infer_instance
    infer_instance
  have := IsIso.of_isIso_comp_right p.functionFieldMap s.functionFieldMap
  apply le_antisymm (dim_birational_surface p dim)
  have base : topologicalKrullDim (Spec (.of A)) = 2 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans dim
  exact base.ge.trans (p.isClosedMap.specializingMap.topologicalKrullDim_le_of_surjective
    p.surjective)

end Surfaces.Geonormal.Taylor
