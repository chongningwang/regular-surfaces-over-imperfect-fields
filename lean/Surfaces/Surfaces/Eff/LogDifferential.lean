/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Differentials

/-! # Logarithmic differentials of transition functions -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace Surfaces.Eff

universe u

variable {X Y : Scheme.{u}} (k : Type u) [Field k] [X.Over (Spec (.of k))]
  {U V : X.Opens}

@[expose] def dlog (a : Γ(X, U)ˣ) : Γ(X.relativeDifferentials k, U) :=
  (↑a⁻¹ : Γ(X, U)) • (X.universalDerivation k).d (X := op U) a.val

@[simp] theorem dlog_one : dlog k (1 : Γ(X, U)ˣ) = 0 := by
  unfold dlog
  rw [Units.val_one, (X.universalDerivation k).d_one, smul_zero]
  rfl

theorem dlog_mul (a b : Γ(X, U)ˣ) : dlog k (a * b) = dlog k a + dlog k b := by
  let D := X.universalDerivation k
  unfold dlog
  rw [Units.val_mul, D.d_mul, smul_add, smul_smul, smul_smul, mul_inv_rev, Units.val_mul,
    mul_assoc, Units.inv_mul, mul_one, mul_right_comm, Units.inv_mul, one_mul, add_comm]
  rfl

@[simp] theorem dlog_inv (a : Γ(X, U)ˣ) : dlog k a⁻¹ = -dlog k a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← dlog_mul, inv_mul_cancel, dlog_one]

theorem dlog_res (i : V ⟶ U) (a : Γ(X, U)ˣ) :
    (X.relativeDifferentials k).presheaf.map i.op (dlog k a) =
      dlog k (Units.map (X.presheaf.map i.op).hom.toMonoidHom a) := by
  unfold dlog
  erw [Scheme.Modules.map_smul]
  exact congrArg (fun x ↦ X.presheaf.map i.op (a⁻¹).val • x)
    ((X.universalDerivation k).d_map i.op a.val).symm

variable {k} {K : Type u} [Field K] [Y.Over (Spec (.of K))] [Algebra k K] {f : Y ⟶ X}

theorem dlog_pull (sq : CommSq f (Y ↘ Spec (.of K)) (X ↘ Spec (.of k)) (Spec.algebraMap k K))
    (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (a : Γ(X, U)ˣ) :
    (relativeDifferentialsPullbackHom sq).app W
      (f.pullbackSectionsLE (X.relativeDifferentials k) U W h (dlog k a)) =
      dlog K (Units.map (f.appLE U W h).hom.toMonoidHom a) := by
  unfold dlog
  erw [LinearMap.map_smulₛₗ, Scheme.Modules.Hom.app_smul]
  exact congrArg (fun x ↦ f.appLE U W h (a⁻¹).val • x)
    (relativeDifferentialsPullbackHom_app_pullbackSectionsLE_d sq U W h a.val)

namespace LineCharts

open projectiveLine

variable (F : Type u) [Field F]

abbrev chart (i : Fin 2) : (projectiveLine F).Opens :=
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule F (Fin 2 → F)) (coord F i)

abbrev both := chart F 0 ⊓ chart F 1

/-- The ratio of the two standard frames of the positive twist. -/
@[expose] def ratio : Γ(projectiveLine F, both F)ˣ where
  val := (projectiveLine F).presheaf.map (homOfLE (show both F ≤ chart F 0 from inf_le_left)).op
    (affineCoordinate F 0)
  inv := (projectiveLine F).presheaf.map (homOfLE (show both F ≤ chart F 1 from inf_le_right)).op
    (affineCoordinate F 1)
  val_inv := affineCoordinate_res_mul F _ _ _
  inv_val := (mul_comm _ _).trans (affineCoordinate_res_mul F _ _ _)

theorem dlog_ratio : dlog F (ratio F) = logDifferential F := by
  rw [logDifferential_def]
  rfl

theorem transition :
    Proj.twistingSheaf.chartGenerator 1 (coord F 1) (coord_mem F 1) (both F) inf_le_right =
      (ratio F).val •
        Proj.twistingSheaf.chartGenerator 1 (coord F 0) (coord_mem F 0) (both F) inf_le_left := by
  apply Proj.twistingSheaf.ext
  intro x
  let := x.val.isPrime
  unfold ratio
  erw [Proj.twistingSheaf.smul_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.twistingSheaf.chartGenerator_apply]
  dsimp only
  erw [val_res_affineCoordinate]
  rw [Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  norm_num [Fin.rev]
  exact mul_comm _ _

theorem trace_dlog_ratio :
    cohomologyOneDifferentialsLinearEquiv F
      (mayerVietorisBoundaryLinear _ _ _ (basicOpen_coord_sup_eq_top F)
        (dlog F (ratio F))) = 1 := by
  rw [dlog_ratio, cohomologyOneDifferentialsLinearEquiv_logDifferential]

end LineCharts

end Surfaces.Eff
