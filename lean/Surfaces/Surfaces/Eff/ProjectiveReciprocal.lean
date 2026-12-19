/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryCurve

/-! # The reciprocal identification of the two projective-line charts
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial TauCeti.SymmetricAlgebra HomogeneousLocalization
open TauCeti.AlgebraicGeometry.projectiveLine

variable {k R : Type u} [CommRing k] [CommRing R] (f : k →+* R) (i : Fin 2) (s : Rˣ)

local notation "𝒜" => homogeneousSubmodule k (Fin 2 → k)

theorem away_reciprocal (h : IsUnit (pointCoordinates k f i s.val (coord k i.rev))) :
    (eval₂RingHom f (s⁻¹).val).comp (awayEquivPolynomial k i.rev).toRingHom =
      Away.lift 𝒜 (pointCoordinates k f i s.val) h := by
  let e := awayEquivPolynomial k i.rev
  let g := Away.lift 𝒜 (pointCoordinates k f i s.val) h
  have eq : eval₂RingHom f (s⁻¹).val = g.comp e.symm.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change eval₂ f (s⁻¹).val (C a) = g (e.symm (algebraMap k k[X] a))
      rw [eval₂_C, AlgEquiv.commutes, HomogeneousLocalization.algebraMap_eq_comp,
        RingHom.comp_apply, ← HomogeneousLocalization.algebraMap_eq]
      exact ((Away.lift_algebraMap _ _ _).trans (pointCoordinates_algebraMap _ _ _ _ _)).symm
    · change eval₂ f (s⁻¹).val X = g (e.symm X)
      unfold g e
      rw [eval₂_X, awayEquivPolynomial_symm_X, Away.lift_mk, Fin.rev_rev,
        pointCoordinates_coord_self, one_mul, pow_one]
      exact Units.inv_unique ((pointCoordinates_coord_rev k f i s.val).symm.trans
        h.unit_spec.symm)
  rw [eq]
  ext a
  exact congrArg g (e.symm_apply_apply a)

theorem polynomial_reciprocal :
    polynomialPoint k f i s.val = polynomialPoint k f i.rev (s⁻¹).val := by
  have h : IsUnit (pointCoordinates k f i s.val (coord k i.rev)) := by
    rw [pointCoordinates_coord_rev]; exact s.isUnit
  rw [polynomialPoint_eq_awayLift, polynomialPoint_def, polynomialChartι_def,
    ← Spec.map_comp_assoc]
  refine (Proj.SpecMap_awayLift_awayι_eq _ (coord_mem k i) one_pos
    (coord_mem k i.rev) one_pos _ h).trans ?_
  congr 2
  apply CommRingCat.hom_ext
  exact (away_reciprocal f i s h).symm

end Surfaces.Eff
