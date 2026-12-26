/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.ProductSpan

/-! # Nonvanishing of the product cocycle after elliptic base change -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u


open CartesianMonoidalCategory LocalBoundary

variable {k : Type u} [Field k]


theorem iso_class_ne {Y : Scheme.{u}} {M N : Y.Modules} (i : M ≅ N)
    (z : Cohomology M 2) : cohomologyMapLinear i.hom 2 z ≠ 0 ↔ z ≠ 0 := by
  constructor
  · rintro h rfl
    exact h (map_zero _)
  · intro h e
    apply h
    have eq := congrArg (cohomologyMapLinear i.inv 2) e
    rw [← LinearMap.comp_apply, ← cohomologyMapLinear_comp, Iso.hom_inv_id,
      cohomologyMapLinear_id, LinearMap.id_apply, map_zero] at eq
    exact eq

theorem DoubleCover.function_ne {Y X : Scheme.{u}} (C : DoubleCover Y)
    (q : Y ⟶ X) (s : Γ(Y, C.overlap)) :
    C.ofFunction q s ≠ 0 ↔ C.boundary (𝟙_ Y.Modules) s ≠ 0 := by
  rw [← iso_class_ne (pullbackObjUnitIso q).symm]
  unfold ofFunction boundary
  rw [connect_map]
  have eq := cohomologyOnZeroEquiv_naturality _ (pullbackObjUnitIso q).inv C.overlap
    ((cohomologyOnZeroEquiv (𝟙_ Y.Modules) C.overlap).symm s)
  erw [AddEquiv.apply_symm_apply] at eq
  erw [Iso.symm_hom, (AddEquiv.eq_symm_apply _).mpr eq]

namespace Binary.Patch

open scoped CategoryTheory.MonObj

variable {E F Z : Over (Spec (.of k))} {D : Binary k} {v : E ⟶ F}
  {n : ℕ} [NeZero n] {d : PointAction (Mu.group k n) E}

theorem nonzero_pull [IsNoetherian (E ⊗ D.obj).left]
    (h : FiniteTorsor (H := Mu.group k n) d v)
    (P : Patch F) (q : E ⊗ D.obj ⟶ Z)
    (nz : (P.grid (fst F D.obj) D (snd F D.obj)).boundary (𝟙_ (F ⊗ D.obj).left.Modules)
      (P.sectionValue (fst F D.obj) (snd F D.obj)) ≠ 0) :
    P.productClass (fst E D.obj ≫ v) (snd E D.obj) q ≠ 0 := by
  let t := h.prod_right D.obj
  let a := v ▷ D.obj
  let b := 𝟙 (F ⊗ D.obj)
  let z := P.productClass (fst F D.obj) (snd F D.obj) b
  have hz : z ≠ 0 := (DoubleCover.function_ne _ b.left _).mpr nz
  have : IsFinite a.left := t.finite
  have hn := pullback_ne_of_split a.left _ (Mu.retraction t _) (Mu.retraction_unit t _) hz
  have he : LineFrame.testClass a.left (q := b.left) rfl z ≠ 0 := by
    simp only [LineFrame.testClass, eqToHom_refl, Category.comp_id]
    exact (iso_class_ne ((pullbackComp a.left b.left).app _) _).mpr hn
  let p := fst E D.obj ≫ v
  let x := snd E D.obj
  let C := P.grid p D x
  have hc : (P.grid (fst F D.obj) D (snd F D.obj)).base a.left = C := by
    change P.grid (a ≫ fst F D.obj) D (a ≫ snd F D.obj) = C
    unfold a
    rw [whiskerRight_fst, whiskerRight_snd]
  unfold z at he
  rw [P.test _ _ b a rfl C hc p x (whiskerRight_fst ..) (whiskerRight_snd ..)
    (P.in_left p x) (P.in_right p x)] at he
  exact (C.function_ne q.left _).mpr ((C.function_ne _ _).mp he)

end Binary.Patch

end Surfaces.Eff
