/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MVLinear
public import Surfaces.Eff.MVNatural
public import Surfaces.Eff.PureComparison

/-! # The degree-two exterior map on representatives -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


open CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

variable {k : Type u} [Field k] (A B : Over (Spec (.of k)))
  (C : PairCover A.left) (D : PairCover B.left)
  (P : InvertibleSheaf A.left) (Q : InvertibleSheaf B.left)

abbrev square := (C.pre (fst A B).left).grid (D.pre (snd A B).left)

/-- Tensor the two pulled-back overlap sections on the common rectangle. -/
@[expose] def boxSection (s : Γ(P.obj, C.both)) (t : Γ(Q.obj, D.both)) :
    Γ((exterior A B P Q).obj, (square A B C D).overlap) :=
  let E := C.pre (fst A B).left
  let F := D.pre (snd A B).left
  (exteriorObj A B P Q).hom.app _ (rect _ _ (F.left E.both) (F.right E.both)
    (C.pull (fst A B).left P.obj s) (D.pull (snd A B).left Q.obj t))

variable (c : C.Affine) (d : D.Affine)

/-- Connect first in the second factor and then in the first. -/
@[expose] def doubleMap :
    let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
    let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
    Cohomology P.obj 1 ⊗[k] Cohomology Q.obj 1 →ₗ[k] Cohomology (exterior A B P Q).obj 2 :=
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
  (cohomologyMapBaseLinear k (A ⊗ B).left (exteriorObj A B P Q).hom 2).comp
    (C.linearProduct (fst A B).left (snd A B).left (k := k)
      (Over.w (fst A B)) (Over.w (snd A B)) P.obj Q.obj D c d)

theorem doubleMap_first (s : Γ(P.obj, C.both)) (t : Γ(Q.obj, D.both)) :
    let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
    let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
    doubleMap A B C D P Q c d (C.first P.obj s ⊗ₜ[k] D.first Q.obj t) =
      (square A B C D).boundary (exterior A B P Q).obj (boxSection A B C D P Q s t) := by
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
  let p := (fst A B).left
  let q := (snd A B).left
  have eq := C.linearProduct_first p q (k := k) (Over.w (fst A B)) (Over.w (snd A B))
    P.obj Q.obj D c d s t
  have e := (C.pre p).classes_apply ((pullback p).obj P.obj) ((pullback q).obj Q.obj)
    (D.pre q) (C.pull p P.obj s) (D.pull q Q.obj t)
  exact (congrArg (cohomologyMapBaseLinear k (A ⊗ B).left (exteriorObj A B P Q).hom 2)
    (eq.trans e)).trans (boundary_map (k := k) (square A B C D) (exteriorObj A B P Q).hom _)

/-- For a square of coefficient maps it suffices to check the sections on the rectangle. -/
theorem doubleMap_natural (K : InvertibleSheaf A.left) (L : InvertibleSheaf B.left)
    (f : P.obj ⟶ K.obj) (g : Q.obj ⟶ L.obj)
    (b : (exterior A B P Q).obj ⟶ (exterior A B K L).obj)
    (h : ∀ s t, b.app _ (boxSection A B C D P Q s t) =
      boxSection A B C D K L (f.app C.both s) (g.app D.both t))
    (x : Cohomology P.obj 1) (y : Cohomology Q.obj 1) :
    let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
    let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
    cohomologyMapBaseLinear k (A ⊗ B).left b 2
      (doubleMap A B C D P Q c d (x ⊗ₜ[k] y)) =
    doubleMap A B C D K L c d
      (cohomologyMapBaseLinear k A.left f 1 x ⊗ₜ[k] cohomologyMapBaseLinear k B.left g 1 y) := by
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
  obtain ⟨s, rfl⟩ := C.first_surjective P.obj c x
  obtain ⟨t, rfl⟩ := D.first_surjective Q.obj d y
  dsimp only
  rw [doubleMap_first, boundary_map, h, PairCover.first_map, PairCover.first_map, doubleMap_first]

end Surfaces.Eff.ProductTrace
