/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ScaleCenters

/-! # The finite map x ↦ xⁿ on each affine chart
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

noncomputable section

variable (k : Type u) [Field k] (n : ℕ) [NeZero n]

/-- The n-th power map on the affine line is finite in all characteristics. -/
theorem finite_pow_X : (aeval (R := k) (X ^ n : k[X])).toRingHom.Finite := by
  let R := RootAlgebra n (X : k[X])
  let g : R →ₐ[k] k[X] :=
    RootAlgebra.lift (aeval (X ^ n : k[X])) X (by rw [aeval_X])
  have surj : Function.Surjective g.toRingHom := by
    let l : k[X] →ₐ[k] R := aeval (RootAlgebra.gen n X)
    have e : g.comp l = AlgHom.id _ _ := by
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply, show l X = RootAlgebra.gen n X from aeval_X _]
      exact RootAlgebra.lift_gen _ _ _
    exact fun p ↦ ⟨l p, DFunLike.congr_fun e p⟩
  have base : (algebraMap k[X] R).Finite := RingHom.finite_algebraMap.mpr
    (Module.Finite.of_basis (RootAlgebra.basis n X (NeZero.pos n)))
  have e : (aeval (R := k) (X ^ n : k[X])).toRingHom =
      g.toRingHom.comp (algebraMap k[X] R) :=
    RingHom.ext fun x ↦ (RootAlgebra.lift_base (n := n) (h := X) _ _ 
      (by rw [aeval_X]) x).symm
  rw [e]
  exact (RingHom.Finite.of_surjective _ surj).comp base

namespace Binary

variable {k} (D : Binary k) (i : Fin 2)

abbrev powMap := specMap (aeval (R := k) (D.x i ^ n))

omit [NeZero n] in
theorem powMap_left :
    (D.powMap n i).left =
      D.baseMap i ≫ Spec.map (CommRingCat.ofHom (aeval (R := k) (X ^ n : k[X])).toRingHom) := by
  rw [baseMap, ← Spec.map_comp]
  apply congrArg Spec.map
  have f : aeval (R := k) (D.x i ^ n) =
      (IsScalarTower.toAlgHom k k[X] (D.Chart i)).comp (aeval (R := k) (X ^ n : k[X])) := by
    apply Polynomial.algHom_ext
    rw [aeval_X, AlgHom.comp_apply, aeval_X, map_pow]
    rfl
  exact congrArg (fun g ↦ CommRingCat.ofHom (AlgHom.toRingHom g)) f

instance powMap_finite : IsFinite (D.powMap n i).left := by
  rw [D.powMap_left]
  have : IsFinite (Spec.map (CommRingCat.ofHom (aeval (R := k) (X ^ n : k[X])).toRingHom)) :=
    (IsFinite.SpecMap_iff _).mpr (finite_pow_X k n)
  exact MorphismProperty.comp_mem _ _ _ (D.baseFinite i) this

end Binary

end

end Surfaces.Eff
