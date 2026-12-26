/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteBaseChange
public import Surfaces.Eff.TensorUnit
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Basic

/-! # Rank cancellation for a finite dual over a nonzero bundle -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red Surfaces.Eff.FiniteDuality

namespace Surfaces.Eff.QuotientTrace

universe u


open FiniteLocallyFreeSheaf

private theorem free_cancel {X : Scheme.{u}} {I : Type u} [Finite I]
    (W : FiniteLocallyFreeSheaf X) (x : X)
    (e : (free X I).obj ≅ (ihom (free X I).obj).obj W.obj)
    (pos : 0 < (free X I).rank x) : W.rank x = 1 := by
  let F := free X I
  let a : F.obj ≅ F.dual.obj :=
    (isFiniteLocallyFree X).ι.mapIso (freeIsoDual X I)
  let b : F.dual.obj ⊗ W.obj ≅ (ihom F.obj).obj W.obj :=
    (asIso (TauCeti.dualTensorIhom (C := X.Modules) F.obj)).app W.obj
  let c : F.obj ≅ (F ⊗ W).obj := e ≪≫ b.symm ≪≫ whiskerRightIso a.symm W.obj
  have h := DFunLike.congr_fun (rank_eq_of_iso (E := F) (F := F ⊗ W) c) x
  rw [rank_tensor_apply] at h
  exact Nat.eq_of_mul_eq_mul_left pos (h.symm.trans (Nat.mul_one _).symm)

private theorem local_cancel {R : CommRingCat.{u}} [IsLocalRing R]
    (A W : FiniteLocallyFreeSheaf (Spec R)) (e : A.obj ≅ (ihom A.obj).obj W.obj)
    (pos : 0 < A.rank (IsLocalRing.closedPoint R)) :
    W.rank (IsLocalRing.closedPoint R) = 1 := by
  let i := A.isoFreeOfIsLocalRing rfl
  let a := (isFiniteLocallyFree (Spec R)).ι.mapIso i
  let b := (MonoidalClosed.internalHom.mapIso a.symm.op).app W.obj
  exact free_cancel W _ (a.symm ≪≫ e ≪≫ b)
    (by rw [← rank_eq_of_iso (E := A) (F := _) a]; exact pos)

/-- Compute on the local scheme at each point, where the finite algebra is free. -/
theorem line_of_comparison {X : Scheme.{u}} (A W : FiniteLocallyFreeSheaf X)
    (e : A.obj ≅ (ihom A.obj).obj W.obj) (pos : ∀ x, 0 < A.rank x) :
    SheafOfModules.isInvertible X W.obj := by
  apply (isInvertible_iff_forall_rank_eq_one W).mpr
  intro x
  let f := X.fromSpecStalk x
  let F := FiniteLocallyFreeSheaf.pullback f
  have eq : (F.obj A).obj ≅ (ihom (F.obj A).obj).obj (F.obj W).obj := by
    rw [show F = FiniteLocallyFreeSheaf.pullback f from rfl, pullback_obj_obj, pullback_obj_obj]
    exact (Scheme.Modules.pullback f).mapIso e ≪≫ (A.pullbackIhomIso f).app W.obj
  let y : Spec (X.presheaf.stalk x) := IsLocalRing.closedPoint _
  have a : 0 < (F.obj A).rank y := (pos (f y)).trans_eq (rank_pullback_apply f A y).symm
  have h := local_cancel (F.obj A) (F.obj W) eq a
  have xy : f y = x := Scheme.fromSpecStalk_closedPoint
  exact (congrArg W.rank xy.symm).trans ((rank_pullback_apply f W y).symm.trans h)

end Surfaces.Eff.QuotientTrace
