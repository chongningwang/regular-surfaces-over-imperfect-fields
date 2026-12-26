/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AffineCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite

/-! # Separating two parts of a principal zero locus -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff.Stein

universe u

/-- An infinitely divisible boundary killed by the same scalar must vanish
when the target is Noetherian. -/
theorem boundary_zero {R M N : Type u} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [_root_.IsNoetherian R N] (δ : M →ₗ[R] N) (r : R)
    (div : ∀ n : ℕ, Function.Surjective (fun x : M ↦ r ^ n • x))
    (x : M) (h : δ (r • x) = 0) : δ x = 0 := by
  let a := algebraMap R (Module.End R N) r
  obtain ⟨n, hn⟩ := a.eventually_iSup_ker_pow_eq.exists
  obtain ⟨z, rfl⟩ := div n x
  have mem : δ z ∈ LinearMap.ker (a ^ (n + 1)) := by
    rw [LinearMap.mem_ker, show a ^ (n + 1) = algebraMap R (Module.End R N) (r ^ (n + 1))
      from (map_pow _ _ _).symm, Module.algebraMap_end_apply, pow_succ', mul_smul]
    rw [_root_.map_smul, _root_.map_smul] at h
    exact h
  have v := (le_iSup (fun m : ℕ ↦ LinearMap.ker (a ^ m)) (n + 1)) mem
  rw [hn, LinearMap.mem_ker, show a ^ n = algebraMap R (Module.End R N) (r ^ n)
    from (map_pow _ _ _).symm, Module.algebraMap_end_apply] at v
  exact (_root_.map_smul δ _ _).trans v

variable {X : Scheme.{u}}

noncomputable abbrev res (U : X.Opens) := (X.presheaf.map U.leTop.op).hom

/-- On a cover whose overlap lies in D(r), split 1/r by Mayer–Vietoris,
then glue a global function congruent to zero and one on the two pieces. -/
theorem separate [_root_.IsNoetherian Γ(X, ⊤) (Cohomology (unit X) 1)]
    (U V : X.Opens) (cover : U ⊔ V = ⊤) (r : Γ(X, ⊤)) (le : U ⊓ V ≤ X.basicOpen r) :
    ∃ (z : Γ(X, ⊤)) (a : Γ(X, U)) (b : Γ(X, V)),
      res U z = res U r * a ∧ res V z = 1 + res V r * b := by
  let W := U ⊓ V
  have inv : IsUnit (res W r) := by
    apply X.toRingedSpace.isUnit_of_isUnit_germ
    intro x hx
    apply (X.mem_basicOpen (res W r) x hx).mp
    rw [show res W r = X.presheaf.map W.leTop.op r from rfl, Scheme.basicOpen_res]
    exact ⟨hx, le hx⟩
  obtain ⟨t, ht⟩ := inv.exists_right_inv
  let M := unit X
  let D := mayerVietorisSectionsDifferenceLinear M U V
  let δ := mayerVietorisBoundaryLinear M U V cover
  have ker : δ (r • (show Γ(M, W) from t)) = 0 := by
    rw [← LinearMap.mem_ker, ker_mayerVietorisBoundaryLinear]
    refine ⟨(show Γ(X, U) from 1, 0), ?_⟩
    erw [mayerVietorisSectionsDifferenceLinear_apply M U V,
      mayerVietorisSectionsDifference_apply M U V]
    change X.presheaf.map (homOfLE inf_le_left : W ⟶ U).op 1 -
      X.presheaf.map (homOfLE inf_le_right : W ⟶ V).op 0 = res W r * t
    rw [map_one, map_zero, sub_zero, ht]
  have div (n : ℕ) : Function.Surjective (fun x : Γ(M, W) ↦ r ^ n • x) := by
    intro x
    refine ⟨t ^ n * (show Γ(X, W) from x), ?_⟩
    change res W (r ^ n) * (t ^ n * _) = (show Γ(X, W) from x)
    rw [map_pow, ← mul_assoc, ← mul_pow, ht, one_pow, one_mul]
  have zero := boundary_zero δ r div _ ker
  rw [← LinearMap.mem_ker, ker_mayerVietorisBoundaryLinear] at zero
  obtain ⟨⟨a, b⟩, eq⟩ := zero
  let c : Γ(M, U) × Γ(M, V) := (0, (1 : Γ(X, V)))
  have hc : D c = -(1 : Γ(X, W)) := by
    unfold D c
    erw [mayerVietorisSectionsDifferenceLinear_apply M U V,
      mayerVietorisSectionsDifference_apply M U V]
    change X.presheaf.map (homOfLE inf_le_left : W ⟶ U).op 0 -
      X.presheaf.map (homOfLE inf_le_right : W ⟶ V).op 1 = -(1 : Γ(X, W))
    rw [map_zero, map_one, zero_sub]
  have glue : D (c + r • (a, b)) = 0 := by
    rw [map_add, _root_.map_smul, hc, show D (a, b) = t from eq]
    change -(1 : Γ(X, W)) + res W r * t = 0
    rw [ht, neg_add_cancel]
  obtain ⟨z, hz⟩ := (exact_mayerVietorisSectionsRestrictionLinear M U V cover _).mp glue
  rw [mayerVietorisSectionsRestrictionLinear_apply] at hz
  refine ⟨z, a, b, ?_, congrArg Prod.snd hz⟩
  exact (congrArg Prod.fst hz).trans (zero_add _)

end Surfaces.Eff.Stein
