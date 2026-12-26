/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MVPairing
public import Surfaces.Eff.MVDescent

/-! # The product of first cohomology classes via two connecting maps -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


namespace PairCover

variable {X Y Z : Scheme.{u}} (p : Z ⟶ X) (q : Z ⟶ Y)
  (M : X.Modules) (N : Y.Modules) (C : PairCover X) (D : PairCover Y)

abbrev coeff := (pullback p).obj M ⊗ (pullback q).obj N

def pull : Γ(M, C.both) →+ Γ((pullback p).obj M, (C.pre p).both) :=
  (p.pullbackSections M C.both).toAddMonoidHom

theorem pull_diff (s : Γ(M, C.U)) (t : Γ(M, C.V)) :
    C.pull p M (restrict M inf_le_left s - restrict M inf_le_right t) =
      restrict ((pullback p).obj M) inf_le_left (p.pullbackSections M C.U s) -
      restrict ((pullback p).obj M) inf_le_right (p.pullbackSections M C.V t) := by
  rw [map_sub]
  exact congrArg₂ (· - ·)
    (p.pullbackSections_restrict M C.U (homOfLE (inf_le_left : C.both ≤ C.U)) s).symm
    (p.pullbackSections_restrict M C.V (homOfLE (inf_le_right : C.both ≤ C.V)) t).symm

def cocycle : Γ(M, C.both) →+ Γ(N, D.both) →+ Cohomology (coeff p q M N) 2 :=
  let B := (C.pre p).classes ((pullback p).obj M) ((pullback q).obj N) (D.pre q)
  ((B.comp (C.pull p M)).flip.comp (D.pull q N)).flip

theorem cocycle_apply (s : Γ(M, C.both)) (t : Γ(N, D.both)) :
    C.cocycle p q M N D s t =
      (C.pre p).classes ((pullback p).obj M) ((pullback q).obj N) (D.pre q)
        (C.pull p M s) (D.pull q N t) := rfl

theorem cocycle_left (s : Γ(M, C.both)) (h : C.first M s = 0) (t : Γ(N, D.both)) :
    C.cocycle p q M N D s t = 0 := by
  obtain ⟨x, y, rfl⟩ := C.first_kernel M s h
  rw [cocycle_apply, pull_diff]
  exact (C.pre p).kill_left _ _ (D.pre q) _ _ _

theorem cocycle_right (t : Γ(N, D.both)) (h : D.first N t = 0) (s : Γ(M, C.both)) :
    C.cocycle p q M N D s t = 0 := by
  obtain ⟨x, y, rfl⟩ := D.first_kernel N t h
  rw [cocycle_apply, pull_diff]
  exact (C.pre p).kill_right _ _ (D.pre q) _ _ _

variable [M.IsQuasicoherent] [N.IsQuasicoherent] (c : C.Affine) (d : D.Affine)

def product : Cohomology M 1 →+ Cohomology N 1 →+ Cohomology (coeff p q M N) 2 :=
  descent (C.first M) (D.first N) (C.first_surjective M c) (D.first_surjective N d)
    (C.cocycle p q M N D) (C.cocycle_left p q M N D) (C.cocycle_right p q M N D)

theorem product_first (s : Γ(M, C.both)) (t : Γ(N, D.both)) :
    C.product p q M N D c d (C.first M s) (D.first N t) = C.cocycle p q M N D s t :=
  descent_apply _ _ _ _ _ _ _ _ _

end PairCover
end Surfaces.Eff.ProductTrace
