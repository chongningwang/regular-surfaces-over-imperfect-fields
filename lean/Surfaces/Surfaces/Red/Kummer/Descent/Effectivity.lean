/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Descent.Realize
public import Surfaces.Red.Kummer.Descent.Datum
public import Surfaces.Red.Kummer.Descent.Compare

/-! # Effective descent data give the prescribed frames -/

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

variable (M : QuasicoherentSheaf S)
  (e : datum f c ≅ (qcohPseudofunctor.toDescentData f).obj M)

/-- The local isomorphisms of the descended module with the tensor unit. -/
def chartIso (i : I) :
    (pullback (f i)).obj (𝟙_ S.Modules) ≅ (pullback (f i)).obj M.obj where
  hom := (e.hom.hom i).hom
  inv := (e.inv.hom i).hom
  hom_inv_id := by
    have h := congrArg (fun φ ↦ φ.hom i) e.hom_inv_id
    rw [Pseudofunctor.DescentData.comp_hom, Pseudofunctor.DescentData.id_hom] at h
    exact congrArg (fun φ ↦ φ.hom) h
  inv_hom_id := by
    have h := congrArg (fun φ ↦ φ.hom i) e.inv_hom_id
    rw [Pseudofunctor.DescentData.comp_hom, Pseudofunctor.DescentData.id_hom] at h
    exact congrArg (fun φ ↦ φ.hom) h

theorem chartIso_relation (Y : Scheme.{u}) (q : Y ⟶ S) (i j : I)
    (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ S.Modules) (M₂ := M.obj)
        (f₁ := f i) (f₂ := f i) (chartIso f c M e i).hom a q q ha ha =
      globalSectionsSmul _ (factor f c q a b ha hb : Γ(Y, ⊤)) ≫
        pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ S.Modules) (M₂ := M.obj)
        (f₁ := f j) (f₂ := f j) (chartIso f c M e j).hom b q q hb hb := by
  refine relation f M.obj q a b ha hb _ _ _ ?_
  exact congrArg (fun φ ↦ φ.hom) (e.hom.comm q a b ha hb)

include e in
theorem realized_of_iso (h : SheafOfModules.isInvertible S M.obj) : Realized f c := by
  refine realized_of_compatible f c ⟨M.obj, h⟩ (chartIso f c M e) ?_
  intro T i j a b
  exact chartIso_relation f c M e T.left T.hom i j a.left b.left (Over.w a) (Over.w b)

/-- Descent for a family needs only effectiveness and reflection of invertibility. -/
theorem realized_of_descent
    [(qcohPseudofunctor.toDescentData f).EssSurj]
    (reflect : ∀ N : QuasicoherentSheaf S,
      (∀ i, Nonempty ((pullback (f i)).obj (𝟙_ S.Modules) ≅ (pullback (f i)).obj N.obj)) →
        SheafOfModules.isInvertible S N.obj) : Realized f c := by
  obtain ⟨N, ⟨α⟩⟩ := Functor.EssSurj.mem_essImage (qcohPseudofunctor.toDescentData f)
    (datum f c)
  exact realized_of_iso f c N α.symm (reflect N (fun i ↦ ⟨chartIso f c N α.symm i⟩))

end Surfaces.Red.Kummer
