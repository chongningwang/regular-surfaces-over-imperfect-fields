/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TorsionQuotient
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-! # Viewing an action of a base-changed group over the original base

An S-point of the curve over B determines its own map S → B.
Use the pullback adjunction on points relative to that map.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open TauCeti.GroupScheme

namespace ForgetAction

variable {S B : Scheme.{u}} (v : B ⟶ S) (E : CommGrp (Over S))

noncomputable abbrev change := (Over.pullback v).mapCommGrp.obj E

noncomputable abbrev points (U : Over B) :
    (U ⟶ (change v E).X) ≃* ((Over.map v).obj U ⟶ E.X) :=
  baseChangePointMulEquiv v E.toGrp U

theorem points_comp {U W : Over B} (g : U ⟶ W) (t : W ⟶ (change v E).X) :
    points v E U (g ≫ t) = (Over.map v).map g ≫ points v E W t :=
  baseChangePointMulEquiv_naturality_left v E.toGrp g t

variable {C : Over B} {T : Over S}

abbrev test (x : T ⟶ (Over.map v).obj C) := Over.mk (x.left ≫ C.hom)

def asTest (x : T ⟶ (Over.map v).obj C) : T ≅ (Over.map v).obj (test v x) :=
  Over.isoMk (Iso.refl T.left) (by
    change 𝟙 _ ≫ (x.left ≫ C.hom) ≫ v = _
    rw [Category.id_comp, Category.assoc]
    exact x.w)

def toCurve (x : T ⟶ (Over.map v).obj C) : test v x ⟶ C := Over.homMk x.left rfl

theorem represent (x : T ⟶ (Over.map v).obj C) :
    ∃ (U : Over B) (r : T ⟶ (Over.map v).obj U) (y : U ⟶ C),
      x = r ≫ (Over.map v).map y ∧ Function.Surjective (fun t ↦ r ≫ points v E U t) := by
  refine ⟨test v x, (asTest v x).hom, toCurve v x, Over.OverMorphism.ext
    (Category.id_comp _).symm, fun t ↦ ?_⟩
  exact ⟨(points v E _).symm ((asTest v x).inv ≫ t), by
    simp only [MulEquiv.apply_symm_apply, Iso.hom_inv_id_assoc]⟩

variable (d : PointAction (change v E).X C)

noncomputable def act (t : T ⟶ E.X) (x : T ⟶ (Over.map v).obj C) :
    T ⟶ (Over.map v).obj C :=
  (asTest v x).hom ≫ (Over.map v).map
    (d.act ((points v E _).symm ((asTest v x).inv ≫ t)) (toCurve v x))

theorem formula {U : Over B} (r : T ⟶ (Over.map v).obj U) (t : U ⟶ (change v E).X)
    (x : U ⟶ C) :
    act v E d (r ≫ points v E U t) (r ≫ (Over.map v).map x) =
      r ≫ (Over.map v).map (d.act t x) := by
  let y := r ≫ (Over.map v).map x
  let g : test v y ⟶ U := Over.homMk r.left (by
    change r.left ≫ U.hom = (r.left ≫ x.left) ≫ C.hom
    rw [Category.assoc, x.w])
  have e : (Over.map v).map g = (asTest v y).inv ≫ r :=
    Over.OverMorphism.ext (Category.id_comp _).symm
  have p : (points v E _).symm ((asTest v y).inv ≫ r ≫ points v E U t) = g ≫ t := by
    apply (points v E _).injective
    rw [MulEquiv.apply_symm_apply, points_comp, e, Category.assoc]
  have q : toCurve v y = g ≫ x := Over.OverMorphism.ext rfl
  change act v E d _ y = _
  rw [act, p, q, ← d.natural, Functor.map_comp, e, Category.assoc, Iso.hom_inv_id_assoc]

noncomputable def action : PointAction E.X ((Over.map v).obj C) where
  act := act v E d
  natural f t x := by
    obtain ⟨U, r, y, rfl, sur⟩ := represent v E x
    obtain ⟨t, rfl⟩ := sur t
    rw [formula, ← Category.assoc, ← Category.assoc f, ← Category.assoc f, formula]
  one x := by
    obtain ⟨U, r, y, rfl, -⟩ := represent v E x
    have w := formula v E d r 1 y
    rwa [map_one, MonObj.comp_one, d.one] at w
  mul s t x := by
    obtain ⟨U, r, y, rfl, sur⟩ := represent v E x
    obtain ⟨s, rfl⟩ := sur s
    obtain ⟨t, rfl⟩ := sur t
    rw [← MonObj.comp_mul, ← map_mul, formula, formula, formula, d.mul]

theorem translation {a : C ⟶ (change v E).X} {n : ℕ} (b : T ⟶ E.X)
    (d : Translation a (multiply (change v E) n))
    (i : (Over.map v).obj C ⟶ T) (h : i ≫ b = points v E C a) :
    Nonempty (Translation (i ≫ b) (multiply E n)) := by
  refine ⟨action v E d.toPointAction, ?_⟩
  intro W t x
  obtain ⟨U, r, y, rfl, sur⟩ := represent v E x
  obtain ⟨t, rfl⟩ := sur t
  change act v E d.toPointAction _ _ ≫ _ = _
  rw [formula, h, multiply_apply, Category.assoc, ← points_comp, d.image, map_mul,
    multiply_apply, map_pow, MonObj.comp_mul, MonObj.comp_pow, Category.assoc, points_comp]

end ForgetAction

end Surfaces.Eff
