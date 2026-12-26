/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryConormal
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! # The Jacobian of the diagonal action on the relative affine plane -/

@[expose] public noncomputable section

namespace Surfaces.Eff.Binary.Plane

open MvPolynomial KaehlerDifferential
universe u

variable {R : Type u} [CommRing R]

/-- Pullback along (x,y) ↦ (a x,b y), with polynomial variables ordered y,x. -/
def diagonal (a b : Rˣ) : Plane R →ₐ[R] Plane R :=
  aeval ![C b.val * X 0, C a.val * X 1]

@[simp] theorem diagonal_x (a b : Rˣ) : diagonal a b (X 1) = C a.val * X 1 := by
  simp [diagonal]

@[simp] theorem diagonal_y (a b : Rˣ) : diagonal a b (X 0) = C b.val * X 0 := by
  simp [diagonal]

@[simp] theorem diagonal_c (a b : Rˣ) (t : R) : diagonal a b (C t) = C t :=
  (diagonal a b).commutes t

/-- Wedge the relative differentials of two polynomial functions in the given order. -/
def wedge (x y : Plane R) : ⋀[Plane R]^2 Ω[Plane R⁄R] :=
  exteriorPower.ιMulti (Plane R) 2 ![D R _ x, D R _ y]

/-- Coefficient in the ordered volume frame dx ∧ dy. -/
def coefficient (R : Type u) [CommRing R] : (⋀[Plane R]^2 Ω[Plane R⁄R]) →ₗ[Plane R] Plane R :=
  exteriorPower.alternatingMapLinearEquiv
    ((mvPolynomialBasis R (Fin 2)).reindex (Equiv.swap 0 1)).det

private theorem volume_basis :
    ![D R (Plane R) (X 1), D R (Plane R) (X 0)] =
      ⇑((mvPolynomialBasis R (Fin 2)).reindex (Equiv.swap 0 1)) := by
    funext i
    fin_cases i <;> simp [Module.Basis.reindex_apply, mvPolynomialBasis_apply]

@[simp] theorem coefficient_volume :
    coefficient R (wedge (X 1) (X 0)) = 1 := by
  rw [coefficient, wedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rw [volume_basis, Module.Basis.det_self]

/-- Every two-form has a unique coefficient in the volume frame. -/
theorem expand (v : ⋀[Plane R]^2 Ω[Plane R⁄R]) :
    coefficient R v • wedge (R := R) (X 1) (X 0) = v := by
  let b := (mvPolynomialBasis R (Fin 2)).reindex (Equiv.swap 0 1)
  let g := (LinearMap.toSpanSingleton (Plane R) _ (wedge (R := R) (X 1) (X 0))).comp
    (coefficient R)
  have h : g = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    refine b.ext_alternating fun i hi ↦ ?_
    let σ : Equiv.Perm (Fin 2) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change (g.compAlternatingMap _) (b ∘ σ) = (LinearMap.id.compAlternatingMap _) (b ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    rw [show ⇑b = _ from (volume_basis (R := R)).symm]
    congr 1
    change coefficient R (wedge (X 1) (X 0)) • wedge (R := R) (X 1) (X 0) = _
    rw [coefficient_volume, one_smul]
    rfl
  exact LinearMap.congr_fun h v

/-- Relative differentials kill the parameters, even on a nonreduced base. -/
theorem differential (c : R) (p : Plane R) :
    D R (Plane R) (C c * p) = (C c : Plane R) • D R (Plane R) p := by
  have hc : D R (Plane R) (C c) = 0 := (D R (Plane R)).map_algebraMap c
  rw [Derivation.leibniz, hc, smul_zero, add_zero]

theorem diagonal_volume (a b : Rˣ) :
    wedge (diagonal a b (X 1)) (diagonal a b (X 0)) =
      (C (a * b).val : Plane R) • wedge (R := R) (X 1) (X 0) := by
  rw [diagonal_x, diagonal_y, wedge, differential, differential]
  have e : ![(C a.val : Plane R) • D R (Plane R) (X 1), (C b.val : Plane R) • D R (Plane R) (X 0)] =
      fun i ↦ (![C a.val, C b.val] i : Plane R) •
        ![D R (Plane R) (X 1), D R (Plane R) (X 0)] i := by
    funext i
    fin_cases i <;> rfl
  rw [e, AlternatingMap.map_smul_univ, Fin.prod_univ_two, Units.val_mul, map_mul]
  rfl

end Surfaces.Eff.Binary.Plane
