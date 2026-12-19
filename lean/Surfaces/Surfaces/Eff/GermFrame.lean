/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DualFrames
public import TauCeti.AlgebraicGeometry.Modules.Stalk

/-! # Frames of an invertible sheaf and their germs
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules MonoidalCategory

variable {X : Scheme.{u}} {L : InvertibleSheaf X}

theorem global_frame [Nonempty X] (triv : mk L = 1) :
    ∃ s : Γ(L.obj, ⊤), Generates L s ∧ s ≠ 0 := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  obtain ⟨e⟩ := mk_eq_one_iff.mp triv
  let f : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ≅ L.obj := e.symm
  refine ⟨f.hom.app ⊤ (1 : Γ(X, ⊤)), ?_, fun z ↦ ?_⟩
  · unfold Generates
    exact ((nonvanishingLocus_hom_app f (1 : Γ(X, ⊤))).trans
      ((nonvanishingLocus_unit (X := X) (1 : Γ(X, ⊤))).trans
        (X.basicOpen_of_isUnit isUnit_one))).ge
  have h : (1 : Γ(X, ⊤)) = 0 := (ConcreteCategory.bijective_of_isIso (f.hom.app ⊤)).1
    (z.trans (map_zero (f.hom.app ⊤).hom).symm)
  exact one_ne_zero h

theorem Generates.stalk_span {s : Γ(L.obj, ⊤)} (gen : Generates L s) (x : X)
    (w : L.obj.presheaf.stalk x) :
    ∃ a : X.presheaf.stalk x, a • L.obj.presheaf.germ ⊤ x trivial s = w := by
  obtain ⟨U, hx, t, rfl⟩ := L.obj.presheaf.exists_germ_eq w
  obtain ⟨a, eq, -⟩ := (gen.restrict U.leTop).coeff t
  refine ⟨X.presheaf.germ U x hx a, ?_⟩
  rw [← eq, germ_smul, TopCat.Presheaf.germ_res_apply]

end Surfaces.Eff
