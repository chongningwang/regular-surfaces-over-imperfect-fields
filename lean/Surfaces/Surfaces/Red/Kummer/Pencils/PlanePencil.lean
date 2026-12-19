/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.ClassGroups.GenericClasses
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! # The coordinate pencil on the affine plane -/

public section
noncomputable section

open Polynomial

namespace Surfaces.Red.Kummer

universe u
variable (k : Type u) [Field k]

private lemma parameter_map : (aeval (C X : k[X][X]) : k[X] →ₐ[k] k[X][X]).toRingHom = C := by
  ext <;> simp [Polynomial.algebraMap_apply]

theorem plane_pencil : GoodPencil k (C X : k[X][X]) := by
  refine ⟨transcendental_iff_injective.mpr ?_, ∅, Set.finite_empty, fun a _ ↦ Or.inl ?_⟩
  · change Function.Injective ((aeval (C X : k[X][X]) : k[X] →ₐ[k] k[X][X]).toRingHom)
    rw [parameter_map]
    exact C_injective
  · rw [Polynomial.algebraMap_apply]
    change Prime (C X - C (C a))
    rw [← map_sub, prime_C_iff]
    exact prime_X_sub_C a

theorem plane_pid : IsPrincipalIdealRing (GenericRing k (C X : k[X][X])) := by
  let F := FractionRing k[X]
  let := Polynomial.algebra k[X] F
  have h : IsLocalization (denominators k (C X : k[X][X])) F[X] := by
    unfold denominators
    rw [parameter_map]
    exact Polynomial.isLocalization _ _
  let e := IsLocalization.algEquiv (denominators k (C X : k[X][X])) F[X]
    (GenericRing k (C X : k[X][X]))
  exact IsPrincipalIdealRing.of_surjective e e.surjective

/-- Apply generic restriction to the projection onto the first coordinate. -/
theorem plane_finite [IsAlgClosed k] :
    Finite (CommRing.Pic k[X][X] ⧸
      (powMonoidHom (α := CommRing.Pic k[X][X]) 2).range) := by
  have := plane_pid k
  apply (plane_pencil k).finite_of_pid
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field k, zero_add]
  exact le_rfl

end Surfaces.Red.Kummer
