/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Descent.Units

/-! # Rank-one descent data from a units cocycle -/

public section
noncomputable section

open CategoryTheory Opposite MonoidalCategory PresheafOfGroups
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat

namespace Surfaces.Red.Kummer

universe u

variable {S : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
  (c : OneCocycle (scalars S).obj (fun i ↦ Over.mk (f i)))

/-- The change of basis on an overlap. The frame action uses the inverse scalar. -/
@[expose] def factor {Y : Scheme.{u}} (q : Y ⟶ S) {i j : I} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) : Γ(Y, ⊤)ˣ :=
  ((GmGrpObjEquiv (hJ := etale_le_fpqc) (Over.mk q)).symm
    (c.ev i j (Over.homMk a ha) (Over.homMk b hb)))⁻¹

theorem factor_res {Y Z : Scheme.{u}} (g : Z ⟶ Y) (q : Y ⟶ S) (r : Z ⟶ S)
    (h : g ≫ q = r) {i j : I} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (a' : Z ⟶ X i) (b' : Z ⟶ X j) (ha' : g ≫ a = a') (hb' : g ≫ b = b') :
    g.appTop (factor f c q a b ha hb : Γ(Y, ⊤)) =
      ↑(factor f c r a' b' (by rw [← ha', Category.assoc, ha, h])
        (by rw [← hb', Category.assoc, hb, h])) := by
  subst a' b'
  let u : Over.mk r ⟶ Over.mk q := Over.homMk g h
  let v : Over.mk q ⟶ Over.mk (f i) := Over.homMk a ha
  let w : Over.mk q ⟶ Over.mk (f j) := Over.homMk b hb
  let e := GmGrpObjEquiv (hJ := etale_le_fpqc) (Over.mk q)
  let e' := GmGrpObjEquiv (hJ := etale_le_fpqc) (Over.mk r)
  have eq : Units.map g.appTop.hom.toMonoidHom (e.symm (c.ev i j v w)) =
      e'.symm (c.ev i j (u ≫ v) (u ≫ w)) := by
    apply e'.injective
    rw [MulEquiv.apply_symm_apply, ← c.ev_precomp]
    exact (GmGrp_map_GmGrpObjEquiv (hJ := etale_le_fpqc) u _).symm.trans
      (congrArg ((scalars S).obj.map u.op) (e.apply_symm_apply _))
  exact congrArg Units.val ((map_inv (Units.map g.appTop.hom.toMonoidHom) _).trans
    (congrArg Inv.inv eq))

theorem factor_comp {Y : Scheme.{u}} (q : Y ⟶ S) {i j k : I}
    (a : Y ⟶ X i) (b : Y ⟶ X j) (d : Y ⟶ X k)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (hd : d ≫ f k = q) :
    factor f c q b d hb hd * factor f c q a b ha hb = factor f c q a d ha hd := by
  unfold factor
  rw [← mul_inv_rev, ← map_mul, c.ev_trans]

abbrev standard (M : S.Modules) :=
  Pseudofunctor.DescentData.ofObj (F := modulesPseudofunctor) (f := f) M

abbrev compareMap (M : S.Modules) {Y : Scheme.{u}} (q : Y ⟶ S) {i j : I}
    (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (pullback a).obj ((pullback (f i)).obj M) ⟶ (pullback b).obj ((pullback (f j)).obj M) :=
  (standard f M).hom q a b ha hb

theorem datum_self {Y : Scheme.{u}} (q : Y ⟶ S) {i : I} (a : Y ⟶ X i)
    (ha : a ≫ f i = q) :
    globalSectionsSmul _ (factor f c q a a ha ha : Γ(Y, ⊤)) ≫
      compareMap f (𝟙_ S.Modules) q a a ha ha = 𝟙 _ := by
    have hs : compareMap f (𝟙_ S.Modules) q a a ha ha = 𝟙 _ :=
      (standard f (𝟙_ S.Modules)).hom_self q a ha
    simp [hs, factor]

theorem datum_comp {Y : Scheme.{u}} (q : Y ⟶ S) {i j k : I}
    (a : Y ⟶ X i) (b : Y ⟶ X j) (d : Y ⟶ X k)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (hd : d ≫ f k = q) :
    (globalSectionsSmul _ (factor f c q a b ha hb : Γ(Y, ⊤)) ≫
      compareMap f (𝟙_ S.Modules) q a b ha hb) ≫
      (globalSectionsSmul _ (factor f c q b d hb hd : Γ(Y, ⊤)) ≫
        compareMap f (𝟙_ S.Modules) q b d hb hd) =
      globalSectionsSmul _ (factor f c q a d ha hd : Γ(Y, ⊤)) ≫
        compareMap f (𝟙_ S.Modules) q a d ha hd := by
    have hc : compareMap f (𝟙_ S.Modules) q a b ha hb ≫
        compareMap f (𝟙_ S.Modules) q b d hb hd =
        compareMap f (𝟙_ S.Modules) q a d ha hd :=
      (standard f (𝟙_ S.Modules)).hom_comp q a b d ha hb hd
    rw [Category.assoc, ← globalSectionsSmul_naturality_assoc, hc,
      ← factor_comp f c q a b d ha hb hd, Units.val_mul, globalSectionsSmul_mul,
      Category.assoc]

set_option maxHeartbeats 800000 in
-- Checking the underlying module maps through the full subcategory is expensive.
/-- A cocycle twists the canonical descent datum of the tensor unit. -/
@[expose] def datum : qcohPseudofunctor.DescentData f where
  obj i := (qcohPseudofunctor.map (f i).op.toLoc).toFunctor.obj
    (⟨𝟙_ S.Modules, inferInstance⟩ : QuasicoherentSheaf S)
  hom Y q i j a b ha hb := ObjectProperty.homMk
    (globalSectionsSmul ((pullback a).obj ((pullback (f i)).obj (𝟙_ S.Modules)))
      (factor f c q a b ha hb : Γ(Y, ⊤)) ≫ compareMap f (𝟙_ S.Modules) q a b ha hb)
  pullHom_hom Z Y g q r h i j a b ha hb a' b' ha' hb' := by
    apply ObjectProperty.hom_ext
    refine (qcohPseudofunctor_pullHom_hom (f₁ := a) (f₂ := b) _ g a' b' ha' hb').trans ?_
    refine (pullHom_globalSectionsSmul_comp (f := a) (f' := b)
      (M := (pullback (f i)).obj (𝟙_ S.Modules)) (N := (pullback (f j)).obj (𝟙_ S.Modules))
      (factor f c q a b ha hb : Γ(Y, ⊤))
      (compareMap f (𝟙_ S.Modules) q a b ha hb) g a' b' ha' hb').trans ?_
    rw [factor_res f c g q r h a b ha hb a' b' ha' hb']
    exact congrArg (globalSectionsSmul _ _ ≫ ·)
      ((standard f (𝟙_ S.Modules)).pullHom_hom g q r h a b ha hb a' b' ha' hb')
  hom_self Y q i a ha := by
    apply ObjectProperty.hom_ext
    exact datum_self f c q a ha
  hom_comp Y q i j k a b d ha hb hd := by
    apply ObjectProperty.hom_ext
    exact datum_comp f c q a b d ha hb hd

end Surfaces.Red.Kummer
