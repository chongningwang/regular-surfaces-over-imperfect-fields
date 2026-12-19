/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Picard.Addition
public import Surfaces.Red.Kummer.Picard.Resize
public import Surfaces.Red.Kummer.Etale.Sequence
public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH
import all TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.AB

/-! # Frame torsors and the étale cohomology class of a line bundle -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry AlgebraicGeometry.Scheme
open TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Kummer

universe u

variable (S : Scheme.{u})

theorem etale_le_fpqc : etaleTopology.{u} ≤ fpqcTopology :=
  etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology

/-- The group acting on frames over the big étale site. -/
abbrev scalars := GmGrp S etaleTopology etale_le_fpqc

/-- The coefficient sheaf of the Kummer sequence has the same sections as the
group acting on frames, up to a universe lift. -/
def liftUnits : Resize.Coeff (scalars S)
    ((abelianSheafToGrpSheaf _).obj (units S)) where
  app U :=
    let F : Sheaf (etaleTopology.over S) AddCommGrpCat.{u} :=
      ⟨S.Gm.obj, S.isSheaf_Gm_of_le etale_le_fpqc⟩
    (abelianSheafToGrpSheafObjEquiv F U).symm.trans
      ((AddEquiv.ulift.symm.toMultiplicative).trans
        (abelianSheafToGrpSheafObjEquiv (units S) U))
  natural _ _ := by rfl

local instance : HasExt.{u + 2} (Sheaf (etaleTopology.over S) AddCommGrpCat.{u + 1}) :=
  HasExt.standard _

local instance : EnoughInjectives (Sheaf (etaleTopology.over S) AddCommGrpCat.{u + 1}) := by
  let : SmallCategory (SmallModel.{u + 1} (Over S)) := smallCategorySmallModel.{u + 1} _
  let : IsGrothendieckAbelian.{u + 1} (Sheaf (etaleTopology.over S) AddCommGrpCat.{u + 1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u + 1} _ _
  infer_instance

/-- Torsors for the ordinary units sheaf compute the cohomology used in Kummer. -/
def torsorEquiv : NonabelianH1 (scalars S) ≃ H1 S :=
  (Resize.classes.{u + 1, u, u, u + 1} (liftUnits S)).trans (NonabelianH1.equivSheafH (units S))

@[simp] theorem torsorEquiv_one : torsorEquiv S 1 = 0 := by
  simp only [torsorEquiv, Equiv.trans_apply, Resize.classes_one, NonabelianH1.equivSheafH_one]

/-- The étale cohomology class of the frame torsor. -/
@[expose] def frameClass : LineBundleClass S → H1 S :=
  torsorEquiv S ∘ LineBundleClass.frameTorsorClass etale_le_fpqc zariskiTopology_le_etaleTopology

@[simp] theorem frameClass_one : frameClass S 1 = 0 := by
  simp [frameClass]

theorem frameClass_injective : Function.Injective (frameClass S) :=
  (torsorEquiv S).injective.comp
    (LineBundleClass.frameTorsorClass_injective etale_le_fpqc zariskiTopology_le_etaleTopology)

/-- Every degree-one class is represented by a frame if and only if every ordinary
étale units torsor is a frame torsor. -/
theorem frameClass_surjective_iff :
    Function.Surjective (frameClass S) ↔
    ∀ P : Torsor (scalars S), ∃ L : InvertibleSheaf S,
      Nonempty (Modules.frameTorsor L.obj etale_le_fpqc zariskiTopology_le_etaleTopology ≅ P) := by
  constructor
  · intro surj P
    obtain ⟨x, hx⟩ := surj (torsorEquiv S (NonabelianH1.mk P))
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective x
    have h := (torsorEquiv S).injective hx
    rw [LineBundleClass.frameTorsorClass_mk] at h
    exact ⟨L, NonabelianH1.mk_eq_mk_iff.mp h⟩
  · intro frames x
    obtain ⟨a, rfl⟩ := (torsorEquiv S).surjective x
    obtain ⟨P, rfl⟩ := NonabelianH1.mk_surjective a
    obtain ⟨L, h⟩ := frames P
    refine ⟨LineBundleClass.mk L, (torsorEquiv S).injective.eq_iff.mpr ?_⟩
    rw [LineBundleClass.frameTorsorClass_mk]
    exact NonabelianH1.mk_eq_mk_iff.mpr h

/-- A natural pairing of ordinary torsors inducing multiplication on scalars
corresponds to addition in étale cohomology. -/
theorem torsorEquiv_pair (P Q R : Torsor (scalars S))
    (m : ∀ U, P.sheaf.obj.obj U → Q.sheaf.obj.obj U → R.sheaf.obj.obj U)
    (res : ∀ {U V} (f : U ⟶ V) x y,
      R.sheaf.obj.map f (m U x y) = m V (P.sheaf.obj.map f x) (Q.sheaf.obj.map f y))
    (act : ∀ U (a b : (scalars S).obj.obj U) x y,
      m U (a • x) (b • y) = (a * b) • m U x y) :
    torsorEquiv S (NonabelianH1.mk R) =
      torsorEquiv S (NonabelianH1.mk P) + torsorEquiv S (NonabelianH1.mk Q) := by
  simp only [torsorEquiv, Equiv.trans_apply, Resize.classes_mk]
  refine add_of_pairing (units S) _ _ _ (fun U x y ↦ ULift.up (m U x.down y.down))
    (fun f x y ↦ congrArg ULift.up (res f x.down y.down)) ?_
  intro U a b x y
  let e := ((liftUnits S).app U).symm
  apply ULift.ext
  change m U (e a • x.down) (e b • y.down) = e (a * b) • m U x.down y.down
  rw [act, map_mul]

end Surfaces.Red.Kummer
