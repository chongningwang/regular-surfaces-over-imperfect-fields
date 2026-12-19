/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Separable.Canonical
public import Surfaces.Red.Duality.FiniteTrace
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-! # Relative canonical classes in a finite flat cartesian square

The two candidate canonical bundles have isomorphic direct images. On the covering
surface the difference is effective by top cohomology. Its degree against a pulled
back ample class vanishes by the projection formula, so the difference vanishes.
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.FiniteProjection

universe u

variable {k l : Type u} [Field k] [Field l] {X Y C D : Scheme.{u}}
    {φ : Y ⟶ X} {g : Y ⟶ D} {f : X ⟶ C} {h : D ⟶ C}

open Scheme.Modules

private def projectLine (φ : Y ⟶ X) (L : InvertibleSheaf X) (M : InvertibleSheaf Y) :
    (pushforward φ).obj
      (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback φ).obj L) M).obj ≅
      L.obj ⊗ (pushforward φ).obj M.obj :=
  let E : FiniteLocallyFreeSheaf X := ⟨L.obj, inferInstance, inferInstance⟩
  (pushforward φ).mapIso (InvertibleSheaf.tensorProductObjIso _ _ ≪≫
    whiskerRightIso (eqToIso ((InvertibleSheaf.pullback_obj_obj φ L).trans
      (FiniteLocallyFreeSheaf.pullback_obj_obj φ E).symm)) M.obj) ≪≫
    ((FiniteLocallyFreeSheaf.pushforwardTensorLeftIso φ E).app M.obj).symm

private def baseChange (sq : IsPullback φ g f h) [IsFinite h] [Flat f]
    (M : D.Modules) [M.IsQuasicoherent] :
    (pullback f).obj ((pushforward h).obj M) ≅ (pushforward φ).obj ((pullback g).obj M) :=
  have := isIso_pushforwardBaseChange_app sq.flip M
  asIso ((pushforwardBaseChange sq.flip.toCommSq).app M)

private def twistHom (P : FiniteLocallyFreeSheaf X) (L M : X.Modules) :
    L ⊗ (ihom P.obj).obj M ≅ (ihom P.obj).obj (L ⊗ M) :=
  have : IsIso (TauCeti.dualTensorIhom (C := X.Modules) P.obj) :=
    isIso_dualTensorIhom_of_isLocallyFree P.obj
  let e := asIso (TauCeti.dualTensorIhom (C := X.Modules) P.obj)
  whiskerLeftIso L (e.app M).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (β_ _ _) M ≪≫ α_ _ _ _ ≪≫ e.app _

variable [IsFinite φ] [Flat φ] [LocallyOfFinitePresentation φ]

/-- The candidate and the actual canonical bundle have isomorphic pushforwards. -/
theorem compare_lines [IsFinite h] [Flat h] [LocallyOfFinitePresentation h] [Flat f]
    (sq : IsPullback φ g f h) (B U : InvertibleSheaf X) (V : InvertibleSheaf Y)
    (W : InvertibleSheaf C) (W' : InvertibleSheaf D)
    (rep : LineBundleClass.mk B * LineBundleClass.pullback f (LineBundleClass.mk W) =
      LineBundleClass.mk U)
    (curve : (pushforward h).obj W'.obj ≅ (ihom (algebra h)).obj W.obj)
    (surface : (pushforward φ).obj V.obj ≅ (ihom (algebra φ)).obj U.obj) :
    Nonempty ((pushforward φ).obj (InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback φ).obj B) ((InvertibleSheaf.pullback g).obj W')).obj ≅
        (pushforward φ).obj V.obj) := by
  rw [LineBundleClass.pullback_mk, ← LineBundleClass.mk_tensorProduct,
    LineBundleClass.mk_eq_mk_iff] at rep
  obtain ⟨u⟩ := rep
  let A : FiniteLocallyFreeSheaf C := ⟨algebra h, isFiniteLocallyFree_pushforward_unit h⟩
  let P : FiniteLocallyFreeSheaf X := ⟨algebra φ, isFiniteLocallyFree_pushforward_unit φ⟩
  let e : (pullback f).obj A.obj ≅ P.obj :=
    baseChange sq _ ≪≫ (pushforward φ).mapIso (pullbackObjUnitIso g)
  let d : (ihom ((pullback f).obj A.obj)).obj ((pullback f).obj W.obj) ≅
      (ihom P.obj).obj ((pullback f).obj W.obj) := (internalHom.mapIso e.symm.op).app _
  let i : B.obj ⊗ (pullback f).obj W.obj ≅ U.obj :=
    whiskerLeftIso B.obj (eqToIso (InvertibleSheaf.pullback_obj_obj f W)).symm ≪≫
      (InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ u
  exact ⟨projectLine φ B _ ≪≫ whiskerLeftIso B.obj
    ((pushforward φ).mapIso (eqToIso (InvertibleSheaf.pullback_obj_obj g W')) ≪≫
      (baseChange sq W'.obj).symm ≪≫ (pullback f).mapIso curve ≪≫
      (FiniteLocallyFreeSheaf.pullbackIhomIso A f).app W.obj ≪≫ d) ≪≫
    twistHom P _ _ ≪≫ (ihom P.obj).mapIso i ≪≫ surface.symm⟩

variable [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [φ.IsOver (Spec (.of k))]
    [Algebra k l] [FiniteDimensional k l] [Y.Over (Spec (.of l))]

omit [Flat φ] [LocallyOfFinitePresentation φ] in
private theorem ranks_of_push {L V : InvertibleSheaf Y}
    (base : (Y ↘ Spec (.of l)) ≫ Spec.algebraMap k l = Y ↘ Spec (.of k))
    (e : (pushforward φ).obj L.obj ≅ (pushforward φ).obj V.obj) (i : ℕ) :
    Module.finrank l (Cohomology L.obj i) = Module.finrank l (Cohomology V.obj i) := by
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := k) (M := l))
  rw [← finrank_cohomology_eq_finrank_mul base, ← finrank_cohomology_eq_finrank_mul base]
  exact ((φ.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k L.obj i).symm.trans
    ((cohomologyBaseLinearEquivOfIso k e i).trans
      (φ.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k V.obj i))).finrank_eq

open TauCeti.AlgebraicGeometry.LineBundleClass RegularSurface

omit [Flat φ] [LocallyOfFinitePresentation φ] in
/-- Isomorphic finite pushforwards detect the canonical class on a regular surface. -/
theorem canonical_of_push (a : RegularSurface k X) (r : RegularSurface l Y)
    (base : (Y ↘ Spec (.of l)) ≫ Spec.algebraMap k l = Y ↘ Spec (.of k))
    {L V : InvertibleSheaf Y} (dual : SerreRanks l (LineBundleClass.mk V))
    (e : (pushforward φ).obj L.obj ≅ (pushforward φ).obj V.obj) :
    LineBundleClass.mk L = LineBundleClass.mk V := by
  have := r.integral
  obtain ⟨M, rep⟩ := mk_surjective ((LineBundleClass.mk L)⁻¹ * LineBundleClass.mk V)
  have mul : LineBundleClass.mk L * LineBundleClass.mk M = LineBundleClass.mk V := by
    rw [rep, mul_inv_cancel_left]
  have pos : 0 < Module.finrank l (Cohomology M.obj 0) := by
    have d := dual L M mul 2 le_rfl
    rw [Nat.sub_self, ranks_of_push base e, dual V (InvertibleSheaf.trivial Y)
      (by rw [mk_trivial, mul_one]) 2 le_rfl, Nat.sub_self,
      finrank_cohomology_zero_trivial_eq_one_of_surjective l r.constants.2] at d
    omega
  obtain ⟨D, eff, d⟩ := r.divisor_of_section M pos
  obtain ⟨P, p⟩ := r.line_surjective (LineBundleClass.mk L)
  have sum : r.line (D + P) = LineBundleClass.mk V := by
    rw [add_comm, r.line_add, p, d, mul]
  have compare (b : LineBundleClass X) :
      chi l (LineBundleClass.pullback φ b * r.line (D + P)) =
        chi l (LineBundleClass.pullback φ b * r.line P) := by
    obtain ⟨T, rfl⟩ := mk_surjective b
    have twist := ranks_of_push base ((projectLine φ T V) ≪≫
      whiskerLeftIso T.obj e.symm ≪≫ (projectLine φ T L).symm)
    rw [sum, p, pullback_mk, ← mk_tensorProduct, ← mk_tensorProduct]
    simp only [chi, eulerCharBelow_mk, Scheme.Modules.eulerCharBelow_succ,
      Scheme.Modules.eulerCharBelow_zero, twist]
  obtain ⟨A, amp⟩ := a.ample
  obtain ⟨H, he⟩ := r.line_surjective (LineBundleClass.pullback φ A)
  have eq : r.pairing D H = 0 := by
    have twist := compare A
    have untwisted := compare 1
    rw [pullback_one, one_mul, one_mul] at untwisted
    rw [← he, ← r.line_add, ← r.line_add] at twist
    have c := r.chi_pairing r.cohomologyBounds H (D + P)
    rw [twist, untwisted, r.chi_pairing r.cohomologyBounds, map_add, LinearMap.add_apply] at c
    omega
  have z := r.effective_zero_of_ample eff (by rw [he]; exact LinearSystem.ample_inverse φ amp) eq
  rw [← sum, z, zero_add, p]

end Surfaces.Red.FiniteProjection
