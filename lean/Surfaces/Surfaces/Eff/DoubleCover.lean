/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.DiagonalBoundary

/-! # Iterated Mayer–Vietoris classes for two covers -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

/-- The inner pair covers the overlap of the outer pair. -/
structure DoubleCover (Y : Scheme.{u}) where
  U : Y.Opens
  V : Y.Opens
  A : Y.Opens
  B : Y.Opens
  outer : U ⊔ V = ⊤
  inner : A ⊔ B = U ⊓ V

namespace DoubleCover

variable {X Y T : Scheme.{u}} (C : DoubleCover Y) (M : Y.Modules)

abbrev overlap := C.A ⊓ C.B

def base (a : T ⟶ Y) : DoubleCover T where
  U := a ⁻¹ᵁ C.U
  V := a ⁻¹ᵁ C.V
  A := a ⁻¹ᵁ C.A
  B := a ⁻¹ᵁ C.B
  outer := congrArg (fun W ↦ a ⁻¹ᵁ W) C.outer
  inner := congrArg (fun W ↦ a ⁻¹ᵁ W) C.inner

def connect (z : cohomologyOn M 0 C.overlap) : Cohomology M 2 :=
  (cohomologyOnTopIso M 2).hom (cohomologyOnRes M 2 C.outer.ge
    (mayerVietorisδ M C.U C.V 1 2 rfl (cohomologyOnRes M 1 C.inner.ge
      (mayerVietorisδ M C.A C.B 0 1 rfl z))))

theorem connect_smul (r : Γ(Y, ⊤)) (z : cohomologyOn M 0 C.overlap) :
    C.connect M (r • z) = r • C.connect M z := by
  simp only [connect, ← cohomologyOnResLinear_apply,
    ← mayerVietorisδLinear_apply, _root_.map_smul]
  erw [← cohomologyOnTopLinearEquiv_apply, ← cohomologyOnTopLinearEquiv_apply, _root_.map_smul]

theorem connect_map {N : Y.Modules} (f : M ⟶ N) (z : cohomologyOn M 0 C.overlap) :
    cohomologyMapLinear f 2 (C.connect M z) =
      C.connect N (cohomologyOnMap f 0 C.overlap z) := by
  rw [connect, cohomologyMapLinear_apply, ← cohomologyOnTopIso_hom_cohomologyOnMap,
    cohomologyOnMap_cohomologyOnRes, cohomologyOnMap_mayerVietorisδ,
    cohomologyOnMap_cohomologyOnRes, cohomologyOnMap_mayerVietorisδ]
  rfl

private theorem pull_res (a : T ⟶ Y) (n : ℕ) {U V : Y.Opens} (h : U ≤ V)
    (z : cohomologyOn M n V) :
    a.cohomologyOnPullback M n U (cohomologyOnRes M n h z) =
      cohomologyOnRes _ n (a.preimage_mono h) (a.cohomologyOnPullback M n V z) := by
  rw [← ConcreteCategory.comp_apply, a.cohomologyOnRes_comp_cohomologyOnPullback]
  rfl

theorem connect_pull (a : T ⟶ Y) (z : cohomologyOn M 0 C.overlap) :
    a.cohomologyPullback M 2 (C.connect M z) =
      (C.base a).connect ((pullback a).obj M) (a.cohomologyOnPullback M 0 C.overlap z) := by
  rw [connect, ← a.cohomologyOnTopIso_hom_cohomologyOnPullback, pull_res,
    a.cohomologyOnPullback_mayerVietorisδ, pull_res, a.cohomologyOnPullback_mayerVietorisδ]
  rfl

def boundary (s : Γ(M, C.overlap)) : Cohomology M 2 :=
  C.connect M ((M.cohomologyOnZeroEquiv C.overlap).symm s)

theorem boundary_smul (r : Γ(Y, ⊤)) (s : Γ(M, C.overlap)) :
    C.boundary M (Y.presheaf.map C.overlap.leTop.op r • s) = r • C.boundary M s := by
  rw [boundary, boundary, ← connect_smul]
  congr 1
  apply (M.cohomologyOnZeroEquiv C.overlap).injective
  rw [cohomologyOnZeroEquiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

theorem boundary_test {q : Y ⟶ X} (a : T ⟶ Y) {w : T ⟶ X} (e : a ≫ q = w)
    (N : X.Modules) (s : Γ((pullback q).obj N, C.overlap)) :
    LineFrame.testClass a e (C.boundary _ s) =
      (C.base a).boundary _ (((pullbackComp a q).hom.app N ≫
        eqToHom (by rw [e]) : _ ⟶ (pullback w).obj N).app _
          (a.pullbackSections _ C.overlap s)) := by
  subst w
  simp only [LineFrame.testClass, boundary, eqToHom_refl, Category.comp_id]
  erw [connect_pull, (C.base a).connect_map _ ((pullbackComp a q).hom.app N)]
  apply congrArg ((C.base a).connect _)
  apply (cohomologyOnZeroEquiv ((pullback (a ≫ q)).obj N) (C.base a).overlap).injective
  erw [cohomologyOnZeroEquiv_naturality, AddEquiv.apply_symm_apply]
  erw [a.cohomologyOnZeroEquiv_cohomologyOnPullback ((pullback q).obj N) C.overlap,
    AddEquiv.apply_symm_apply]

end DoubleCover

end Surfaces.Eff
