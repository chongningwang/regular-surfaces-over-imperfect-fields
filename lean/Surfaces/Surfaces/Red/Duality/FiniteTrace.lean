/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.FiniteProjection
public import Surfaces.Red.Duality.Representing
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Finite pushforward of a sheaf representing top cohomology -/

public section
noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Red

universe u

variable {k l : Type u} [Field k] [Field l] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] {n : ℕ}

section Constants

variable [Algebra k l] [FiniteDimensional k l] [Y.Over (Spec (.of l))]

private theorem dual_restrict (t : l →ₗ[k] k) (one : t 1 = 1)
    (V : Type*) [AddCommGroup V] [Module l V] [Module k V] [IsScalarTower k l V]
    [FiniteDimensional l V] :
    Function.Bijective (fun a : V →ₗ[l] l ↦ t.comp (a.restrictScalars k)) := by
  let F : (V →ₗ[l] l) →ₗ[k] (V →ₗ[k] k) :=
    { toFun := fun a ↦ t.comp (a.restrictScalars k)
      map_add' := fun a b ↦ by ext x; exact map_add t (a x) (b x)
      map_smul' := fun r a ↦ by ext x; exact map_smul t r (a x) }
  have := Module.Finite.trans l (R := k) (M := V)
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    ext x
    by_contra ne
    have h : t (a ((a x)⁻¹ • x)) = 0 := DFunLike.congr_fun ha _
    rw [a.map_smul, smul_eq_mul, inv_mul_cancel₀ ne, one] at h
    exact one_ne_zero h
  have dim : Module.finrank k (V →ₗ[l] l) = Module.finrank k (V →ₗ[k] k) := by
    rw [← Module.finrank_mul_finrank k l, Subspace.dual_finrank_eq,
      Subspace.dual_finrank_eq, Module.finrank_mul_finrank]
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩

/-- Composing with a functional taking 1 to 1 works even over inseparable constants. -/
theorem TraceDuality.restrict {W : Y.Modules} (can : TraceDuality l Y n W)
    (base : (Y ↘ Spec (.of l)) ≫ Spec.algebraMap k l = Y ↘ Spec (.of k))
    (fin : ∀ M : Y.Modules, M.IsFinitePresentation → FiniteDimensional l (Cohomology M n)) :
    TraceDuality k Y n W := by
  obtain ⟨tr, ht⟩ := can
  obtain ⟨t, one⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : l) ≠ 0)
  have := isScalarTower_cohomology_of_comp_eq base W n
  refine ⟨t.comp (tr.restrictScalars k), fun M fp ↦ ?_⟩
  have := isScalarTower_cohomology_of_comp_eq base M n
  have := fin M fp
  convert (dual_restrict t one (Cohomology M n)).comp (ht M fp) using 1
  ext b x
  simp only [Function.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    cohomologyMapBaseLinear_apply]
  rfl

end Constants

namespace FiniteProjection

variable (f : Y ⟶ X)

abbrev algebra := (pushforward f).obj (𝟙_ Y.Modules)

def compare (E : FiniteLocallyFreeSheaf X) :
    (pushforward f).obj ((pullback f).obj E.obj) ≅ algebra f ⊗ E.obj :=
  project f E ≪≫ β_ _ _

theorem compare_natural (E F : FiniteLocallyFreeSheaf X) (a : E.obj ⟶ F.obj) :
    (pushforward f).map ((pullback f).map a) ≫ (compare f F).hom =
      (compare f E).hom ≫ algebra f ◁ a := by
  rw [compare, compare, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    project_natural, Category.assoc, Category.assoc, BraidedCategory.braiding_naturality_left]

variable [IsFinite f] [f.IsOver (Spec (.of k))]

variable (k) in
/-- Compute the cohomology of a pulled back bundle using the finite algebra downstairs. -/
def cohom (E : FiniteLocallyFreeSheaf X) (n : ℕ) :
    Cohomology ((pullback f).obj E.obj) n ≃ₗ[k] Cohomology (algebra f ⊗ E.obj) n :=
  (f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage k _
    (f.isZero_higherDirectImage_succ_of_isAffineHom ((pullback f).obj E.obj)) n).symm.trans
    (cohomologyBaseLinearEquivOfIso k (compare f E) n)

variable (k) in
theorem cohom_natural (E F : FiniteLocallyFreeSheaf X) (a : E.obj ⟶ F.obj)
    (x : Cohomology ((pullback f).obj E.obj) n) :
    cohom k f F n (cohomologyMapBaseLinear k Y ((pullback f).map a) n x) =
      cohomologyMapBaseLinear k X (algebra f ◁ a) n (cohom k f E n x) := by
  obtain ⟨y, rfl⟩ := (f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage k _
    (f.isZero_higherDirectImage_succ_of_isAffineHom ((pullback f).obj E.obj)) n).surjective x
  have nat := f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage_naturality k
    ((pullback f).map a) (f.isZero_higherDirectImage_succ_of_isAffineHom ((pullback f).obj E.obj))
    (f.isZero_higherDirectImage_succ_of_isAffineHom ((pullback f).obj F.obj)) n y
  rw [← nat]
  simp only [cohom, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    cohomologyBaseLinearEquivOfIso_apply, ← LinearMap.comp_apply,
    ← cohomologyMapBaseLinear_comp, compare_natural]

/-- Finite duality on vector bundles. Both sides represent the dual of top
cohomology after pullback, and both are themselves finite locally free. -/
theorem push_dual [Flat f] [LocallyOfFinitePresentation f] {W : X.Modules} {V : Y.Modules}
    (hw : isFiniteLocallyFree X W) (hv : isFiniteLocallyFree Y V)
    (can : TraceDuality k X n W) (dual : TraceDuality k Y n V) :
    Nonempty ((pushforward f).obj V ≅ (ihom (algebra f)).obj W) := by
  obtain ⟨t, ht⟩ := can
  obtain ⟨s, hs⟩ := dual
  have ha := isFiniteLocallyFree_pushforward_unit f
  let adj := pullbackPushforwardAdjunction f
  let left (E : FiniteLocallyFreeSheaf X) :
      (E.obj ⟶ (pushforward f).obj V) ≃ Module.Dual k (Cohomology ((pullback f).obj E.obj) n) :=
    (adj.homEquiv _ _).symm.trans (Equiv.ofBijective _ (hs _ inferInstance))
  let right (E : FiniteLocallyFreeSheaf X) :
      (E.obj ⟶ (ihom (algebra f)).obj W) ≃
        Module.Dual k (Cohomology ((pullback f).obj E.obj) n) :=
    (((ihom.adjunction (algebra f)).homEquiv _ _).symm.trans (Equiv.ofBijective _
      (ht _ ((isMonoidal_isFiniteLocallyFree X).prop_tensor _ _ ha E.property).2))).trans
        (cohom k f E n).dualMap.toEquiv
  refine ⟨represent (isFiniteLocallyFree X) (isFiniteLocallyFree_pushforward f hv)
    ((isMonoidalClosed_isFiniteLocallyFree X).prop_ihom _ _ ha hw)
    (fun T h ↦ (left ⟨T, h⟩).trans (right ⟨T, h⟩).symm) ?_⟩
  intro T U hT hU a b
  let E : FiniteLocallyFreeSheaf X := ⟨T, hT⟩
  let F : FiniteLocallyFreeSheaf X := ⟨U, hU⟩
  let c := (right F).symm (left F b)
  have eq : right F c = left F b := Equiv.apply_symm_apply _ _
  apply (right E).injective
  change right E ((right E).symm (left E (a ≫ b))) = right E (a ≫ c)
  rw [Equiv.apply_symm_apply]
  ext x
  have test := DFunLike.congr_fun eq (cohomologyMapBaseLinear k Y ((pullback f).map a) n x)
  change t (cohomologyMapBaseLinear k X (uncurry c) n (cohom k f F n
    (cohomologyMapBaseLinear k Y ((pullback f).map a) n x))) =
    s (cohomologyMapBaseLinear k Y ((adj.homEquiv _ _).symm b) n
      (cohomologyMapBaseLinear k Y ((pullback f).map a) n x)) at test
  change s (cohomologyMapBaseLinear k Y ((adj.homEquiv _ _).symm (a ≫ b)) n x) =
    t (cohomologyMapBaseLinear k X (uncurry (a ≫ c)) n (cohom k f E n x))
  rw [Adjunction.homEquiv_naturality_left_symm, uncurry_natural_left,
    cohomologyMapBaseLinear_comp, cohomologyMapBaseLinear_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]
  rw [cohom_natural k f E F] at test
  exact test.symm

end FiniteProjection
end Surfaces.Red
