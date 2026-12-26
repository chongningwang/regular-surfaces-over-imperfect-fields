/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MVGrid

/-! # The double boundary kills changes of representative in either factor -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


namespace PairCover

variable {X : Scheme.{u}} (M N : X.Modules) (C D : PairCover X)

def grid : DoubleCover X where
  U := C.U
  V := C.V
  A := C.both ⊓ D.U
  B := C.both ⊓ D.V
  outer := C.cover
  inner := le_antisymm (sup_le inf_le_left inf_le_left) (D.row_cover C.both)

def outer (n : ℕ) : cohomologyOn M n C.both →+ Cohomology M (n + 1) :=
  (C.finish M _).comp (mayerVietorisδ M C.U C.V n (n + 1) rfl).hom

def classes : Γ(M, C.both) →+ Γ(N, D.both) →+ Cohomology (M ⊗ N) 2 where
  toFun s :=
    { toFun := fun t ↦ C.outer (M ⊗ N) 1 (D.row M N C.both s t)
      map_zero' := by simp only [row, rect, map_zero, tmulRight_zero]
      map_add' := by
        intro x y
        simp only [row, rect, map_add, tmulRight_add] }
  map_zero' := by
    ext t
    change C.outer _ 1 (D.row M N C.both 0 t) = 0
    simp only [row, rect, map_zero]
  map_add' := by
    intro x y
    ext t
    change C.outer _ 1 (D.row M N C.both (x + y) t) =
      C.outer _ 1 (D.row M N C.both x t) + C.outer _ 1 (D.row M N C.both y t)
    simp only [row, rect, map_add]

theorem classes_apply (s : Γ(M, C.both)) (t : Γ(N, D.both)) :
    C.classes M N D s t = (C.grid D).boundary (M ⊗ N)
      (rect M N (D.left C.both) (D.right C.both) s t) := rfl

theorem kill_left (s : Γ(M, C.U)) (v : Γ(M, C.V)) (t : Γ(N, D.both)) :
    C.classes M N D (restrict M inf_le_left s - restrict M inf_le_right v) t = 0 := by
  rw [map_sub, AddMonoidHom.sub_apply]
  let a := D.row M N C.U s t
  let b := D.row M N C.V v t
  change C.outer _ 1 (D.row _ _ _ _ _) - C.outer _ 1 (D.row _ _ _ _ _) = 0
  rw [← map_sub, row_res, row_res]
  exact (congrArg (cohomologyOnTopIso (M ⊗ N) 2).hom
    (cut_kill (M ⊗ N) C.U C.V ⊤ C.cover.ge 1 a b)).trans (map_zero _)

theorem kill_right (s : Γ(M, C.both)) (t : Γ(N, D.U)) (v : Γ(N, D.V)) :
    C.classes M N D s (restrict N inf_le_left t - restrict N inf_le_right v) = 0 := by
  change C.outer _ 1 (D.row _ _ _ _ _) = 0
  rw [row_kill, map_zero]

private theorem res_smul {U W : X.Opens} (i : W ≤ U) (r : Γ(X, ⊤)) (s : Γ(M, U)) :
    restrict M i (X.presheaf.map U.leTop.op r • s) =
      X.presheaf.map W.leTop.op r • restrict M i s := by
  unfold restrict
  change M.presheaf.map (homOfLE i).op (_ • _) = _
  rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem classes_left (r : Γ(X, ⊤)) (s : Γ(M, C.both)) (t : Γ(N, D.both)) :
    C.classes M N D (X.presheaf.map C.both.leTop.op r • s) t = r • C.classes M N D s t := by
  rw [classes_apply, classes_apply, ← DoubleCover.boundary_smul]
  unfold rect
  exact congrArg ((C.grid D).boundary (M ⊗ N))
    ((congrArg (tmulRight M (restrict N (D.right C.both) t))
      (res_smul M (D.left C.both) r s)).trans (LinearMap.map_smul _ _ _))

theorem classes_right (r : Γ(X, ⊤)) (s : Γ(M, C.both)) (t : Γ(N, D.both)) :
    C.classes M N D s (X.presheaf.map D.both.leTop.op r • t) = r • C.classes M N D s t := by
  rw [classes_apply, classes_apply, ← DoubleCover.boundary_smul]
  unfold rect
  exact congrArg ((C.grid D).boundary (M ⊗ N))
    ((congrArg (fun x ↦ tmulRight M x (restrict M (D.left C.both) s))
      (res_smul N (D.right C.both) r t)).trans (tmulRight_smul M _ _ _))

end PairCover
end Surfaces.Eff.ProductTrace
