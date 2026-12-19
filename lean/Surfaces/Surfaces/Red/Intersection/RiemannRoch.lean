/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Euler

/-! # Riemann–Roch and numerical adjunction by differencing the surface Euler characteristic -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X)

theorem line_add (D E : SchemeWeilDivisor X) : h.line (D + E) = h.line D * h.line E := by
  let g := fun (i : CodimensionOnePoint X) (n : ℤ) ↦
    ((LineBundleClass.mk (h.cartier i).toInvertibleSheaf)⁻¹) ^ n
  exact Finsupp.prod_add_index' (h := g) (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)

@[simp] theorem line_zero : h.line 0 = 1 := by simp [line]

theorem line_prime (t : CodimensionOnePoint X) :
    h.line (Finsupp.single t 1) = (LineBundleClass.mk (h.cartier t).toInvertibleSheaf)⁻¹ := by
  simp [line]

variable (bounds : CohomologyBounds k X)
include bounds

theorem chi_step (D : SchemeWeilDivisor X) (t : CodimensionOnePoint X) :
    chi k (h.line D) - chi k (h.line (D - Finsupp.single t 1)) =
      row h t D + (weight k t - curveGenus k t) := by
  let _ := curveOver k t
  have sub : h.line (D - Finsupp.single t 1) =
      h.line D * LineBundleClass.mk (h.cartier t).toInvertibleSheaf := by
    have e := h.line_add (D - Finsupp.single t 1) (Finsupp.single t 1)
    rw [sub_add_cancel, h.line_prime] at e
    rw [e, inv_mul_cancel_right]
  have step := h.restrict_chi bounds t (h.line D)
  rw [sub, step, row, h.pairing_eq_degree, intersectionNumber_def,
    eulerDegree_eq_eulerCharBelow_sub, eulerCharBelow_one, Scheme.Modules.eulerCharBelow_two]
  unfold weight curveGenus
  abel

/-- The second difference in a prime direction is the degree on that prime. -/
theorem chi_pairing (D E : SchemeWeilDivisor X) :
    chi k (h.line (D + E)) - chi k (h.line E) =
      chi k (h.line D) - chi k (1 : LineBundleClass X) + h.pairing E D := by
  let f (B : SchemeWeilDivisor X) :=
    chi k (h.line (D + B)) - chi k (h.line B) - h.pairing B D
  have step (B : SchemeWeilDivisor X) (t : CodimensionOnePoint X) :
      f (B + Finsupp.single t 1) = f B := by
    have e := h.chi_step bounds (D + (B + Finsupp.single t 1)) t
    have e' := h.chi_step bounds (B + Finsupp.single t 1) t
    rw [← add_assoc, add_sub_cancel_right, add_assoc, map_add (row h t)] at e
    rw [add_sub_cancel_right] at e'
    unfold f
    rw [map_add h.pairing, LinearMap.add_apply]
    unfold row at e e'
    omega
  have shift (B : SchemeWeilDivisor X) : ∀ A, f (A + B) = f A := by
    induction B using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ih jh => intro A; rw [← add_assoc, jh, ih]
    | single t n =>
      induction n using Int.inductionOn' (b := 0) with
      | zero => simp
      | succ n _ ih => intro A; rw [Finsupp.single_add, ← add_assoc, step, ih]
      | pred n _ ih =>
        intro A
        rw [← step (A + Finsupp.single t (n - 1)) t, add_assoc, ← Finsupp.single_add,
          sub_add_cancel, ih]
  have eq := shift E 0
  simp only [f, zero_add, add_zero, h.line_zero, map_zero, LinearMap.zero_apply] at eq
  omega

/-- Surface Riemann–Roch, with denominators cleared. -/
theorem riemannRoch {K : SchemeWeilDivisor X} (dual : SerreRanks k (h.line K))
    (D : SchemeWeilDivisor X) :
    2 * (chi k (h.line D) - chi k (1 : LineBundleClass X)) = h.pairing D (D - K) := by
  have e := h.chi_pairing bounds (K - D) D
  have d := chi_dual dual (show h.line (K - D) * h.line D = h.line K by
    rw [← h.line_add, sub_add_cancel])
  have z := chi_dual dual (show h.line K * 1 = h.line K by simp)
  rw [sub_add_cancel, d, z, map_sub] at e
  rw [map_sub]
  omega

theorem adjunction_of_serre {K : SchemeWeilDivisor X} (dual : SerreRanks k (h.line K))
    (t : CodimensionOnePoint X) :
    row h t K + h.entry t t = 2 * (curveGenus k t : ℤ) - 2 * weight k t := by
  have e := h.riemannRoch bounds dual (Finsupp.single t 1)
  have d := h.chi_step bounds (Finsupp.single t 1) t
  rw [map_sub, h.pairing_single, one_mul, one_mul] at e
  rw [sub_self, h.line_zero, row, h.pairing_single, one_mul, one_mul] at d
  unfold row
  omega

end Surfaces.Red.RegularSurface
