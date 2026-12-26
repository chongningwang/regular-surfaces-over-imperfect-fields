/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ProjectionProjective
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Normality of the standard affine charts of the plane -/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

namespace Surfaces.Eff.CanonicalExistence

universe u

variable (k : Type u) [Field k] (i : Index.{u})

/-- Evaluating the selected coordinate at one realizes the chart as a ring
retract of a polynomial ring. The retraction sends each variable to its ratio. -/
theorem patch_normal : IsIntegrallyClosed Γ(plane k, patch k i) := by
  let P := MvPolynomial Index.{u} k
  let b := Pi.basisFun k Index.{u}
  let x := coord k i
  let D := Away (grading k) x
  let d : SymmetricAlgebra k (Index.{u} → k) →ₐ[k] P :=
    SymmetricAlgebra.lift (b.constr k (fun j ↦ if j = i then 1 else MvPolynomial.X j))
  have dx : d x = 1 := by
    unfold x coord d b
    rw [SymmetricAlgebra.lift_ι_apply, Module.Basis.constr_basis, ite_eq_left rfl]
  have u : IsUnit (d x) := dx.symm ▸ isUnit_one
  let r : P →ₐ[k] D := MvPolynomial.aeval fun j ↦
    Away.mk (grading k) (degree k i) 1 (coord k j) (by simpa using degree k j)
  let T := Localization.Away x
  let f := IsScalarTower.toAlgHom k (SymmetricAlgebra k (Index.{u} → k)) T
  let g := (IsScalarTower.toAlgHom k D T).comp (r.comp d)
  let c : T := IsLocalization.Away.invSelf x
  have scale (m) : g (SymmetricAlgebra.ι k _ m) = c * f (SymmetricAlgebra.ι k _ m) := by
    suffices e : g.toLinearMap.comp (SymmetricAlgebra.ι k _) =
        c • (f.toLinearMap.comp (SymmetricAlgebra.ι k _)) from
      DFunLike.congr_fun e m
    apply b.ext
    intro j
    change g (coord k j) = c * f (coord k j)
    by_cases hj : j = i
    · subst j
      change algebraMap D T (r (d x)) = c * algebraMap _ T x
      rw [dx, map_one, map_one, mul_comm, IsLocalization.Away.mul_invSelf]
    have dj : d (coord k j) = MvPolynomial.X j := by
      unfold coord d b
      rw [SymmetricAlgebra.lift_ι_apply, Module.Basis.constr_basis, ite_eq_right hj]
    change algebraMap D T (r (d (coord k j))) = c * algebraMap _ T (coord k j)
    rw [dj, show r (MvPolynomial.X j) = _ from MvPolynomial.aeval_X _ _,
      HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk',
      TauCeti.Localization.mk'_pow_eq_invSelf_pow_mul, pow_one]
  have left : Function.LeftInverse r.toRingHom (Away.lift (grading k) d.toRingHom u) := by
    intro z
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (grading k) (degree k i) z
    rw [Away.lift_mk]
    have one : u.unit = 1 := Units.ext dx
    rw [one, one_pow, inv_one, Units.val_one, mul_one]
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, Localization.mk_eq_mk', TauCeti.Localization.mk'_pow_eq_invSelf_pow_mul]
    exact AlgHom.apply_eq_pow_mul_of_forall_ι_eq f g c scale (by simpa using ha)
  have : IsIntegrallyClosed D := left.isIntegrallyClosed
  exact IsIntegrallyClosed.of_equiv
    (Proj.basicOpenIsoAway (grading k) x (degree k i) (by decide)).commRingCatIsoToRingEquiv

end Surfaces.Eff.CanonicalExistence
