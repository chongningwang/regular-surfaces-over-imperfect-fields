/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.LocalBoundary
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens

/-! # The binary generator as a connecting class -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

namespace LocalBoundary

variable {X Y : Scheme.{u}}


theorem whole_ne (U V : X.Opens) (h : U ⊔ V = ⊤) (s : Γ(X, U ⊓ V))
    (nz : mayerVietorisBoundaryLinear (𝟙_ X.Modules) U V h s ≠ 0) : whole U V h.ge s ≠ 0 := by
  intro he
  have inj {W : X.Opens} (e : W = ⊤) :
      Function.Injective (cohomologyOnRes (𝟙_ X.Modules) 1 e.ge) := by
    subst W
    rw [cohomologyOnRes_refl]
    exact Function.injective_id
  unfold whole delta at he
  have hv := (ConcreteCategory.bijective_of_isIso
    (cohomologyOnTopIso (𝟙_ X.Modules) 1).hom).injective (he.trans (map_zero _).symm)
  have zero := inj h (hv.trans (map_zero _).symm)
  apply nz
  erw [mayerVietorisBoundaryLinear_apply]
  have h0 : TauCeti.CategoryTheory.mayerVietorisSectionClass (Opens.mayerVietorisSquare U V)
      ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj (𝟙_ X.Modules)) s = 0 := by
    erw [TauCeti.CategoryTheory.mayerVietorisSectionClass_apply]
    have ez : cohomologyOnZeroEquiv (𝟙_ X.Modules) (U ⊓ V) =
        TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv
          ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj (𝟙_ X.Modules)) (U ⊓ V) :=
      AddEquiv.ext (cohomologyOnZeroEquiv_apply _ _)
    rw [ez] at zero
    exact zero
  erw [h0, map_zero]

variable {k : Type u} [Field k] (D : Binary k)

theorem gap_span (t : Cohomology (𝟙_ D.curve.Modules) 1) :
    ∃ c : k, c • whole (D.ι 0).opensRange (D.ι 1).opensRange
      D.two_charts.ge D.gapFunction = t := by
  apply (finrank_eq_one_iff_of_ne_zero' _ (whole_ne _ _ D.two_charts D.gapFunction
    D.gapClass_ne)).mp D.h1

end LocalBoundary

end Surfaces.Eff
