/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Picard.EtalePicard
public import Surfaces.Red.Kummer.Descent.Symbols

/-! # Effectivity of arbitrary étale units cocycles -/

public section
noncomputable section

open CategoryTheory Opposite CategoryTheory.Sheaf PresheafOfGroups
open AlgebraicGeometry

namespace Surfaces.Red.Kummer

universe u

section

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{u}} {H : Sheaf J GrpCat.{u + 1}} (e : Resize.Coeff G H)
  {I : Type u} {U : I → C} (c : OneCocycle G.obj U)

private def liftCocycle : OneCocycle H.obj U where
  ev i j T a b := e.app (op T) (c.ev i j a b)
  ev_precomp i j T V f a b := by rw [← e.natural, c.ev_precomp]
  ev_trans i j k T a b d := by rw [← map_mul, c.ev_trans]

private theorem transport (R : Torsor H) (x : ∀ i, R.sheaf.obj.obj (op (U i)))
    (hx : ∀ (i j : I) {T : C} (a : T ⟶ U i) (b : T ⟶ U j),
      R.sheaf.obj.map a.op (x i) = e.app _ (c.ev i j a b) • R.sheaf.obj.map b.op (x j))
    (P : Torsor G) (f : R ⟶ Resize.up.{u + 1, u, u, u + 1} e P) :
    ∃ p : ∀ i, P.sheaf.obj.obj (op (U i)), transition P (U := U) p = c := by
  let p := fun i ↦ (f.hom.hom.app _ (x i)).down
  have aux (i : I) {T : C} (a : T ⟶ U i) :
      (f.hom.hom.app _ (R.sheaf.obj.map a.op (x i))).down =
        P.sheaf.obj.map a.op (p i) :=
    congrArg ULift.down (ConcreteCategory.congr_hom (f.hom.hom.naturality a.op) (x i))
  refine ⟨p, ?_⟩
  suffices (transition P (U := U) p).ev = c.ev by
    generalize transition P (U := U) p = d at *
    cases d
    cases c
    exact (OneCocycle.mk.injEq _ _ _ _).mpr (OneCochain.ext this)
  funext i j T a b
  apply P.smul_left_injective (P.sheaf.obj.map b.op (p j))
  refine (ratio_smul P (P.sheaf.obj.map a.op (p i)) _).trans ?_
  rw [← aux, ← aux, hx i j a b, f.map_smul]
  change (e.app _).symm (e.app _ (c.ev i j a b)) • _ = _
  rw [MulEquiv.symm_apply_apply]
  rfl

end

/-- Every étale units cocycle on a cover by affines is induced by local frames
of an invertible sheaf on the base. -/
theorem effectiveUnits (S : Scheme.{u}) : EffectiveUnits S := by
  intro 𝒰 _ c
  let e := liftUnits S
  obtain ⟨R, x, hx⟩ := Symbols.exists_torsor (liftCocycle e c) (charts_cover 𝒰)
  obtain ⟨P, h⟩ := Resize.up_surjective.{u + 1, u, u, u + 1} e R
  obtain ⟨i⟩ := NonabelianH1.mk_eq_mk_iff.mp h
  obtain ⟨L, ⟨j⟩⟩ := frameDescent S P
  exact ⟨L, transport e c R x hx _ (i.inv ≫ Resize.upHom e j.inv)⟩

end Surfaces.Red.Kummer
