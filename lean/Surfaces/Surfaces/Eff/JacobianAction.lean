/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.JacobianRigidity
public import Surfaces.Eff.DualTranslation
public import Surfaces.Eff.SecondFibration

/-! # The action on the smooth generic curve

The only Jacobian input is the usual torsor structure of a smooth
proper genus-one curve with exact constants. Neither a map to an
elliptic curve nor an isogeny is part of that input.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

open Scheme.Modules

/-- Classical existence of the Jacobian torsor of a genus-one curve. -/
@[expose] def GenusOneActions (k : Type u) [Field k] : Prop :=
  ∀ {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k],
    Function.Bijective (baseRingToGlobalSections k C) → Scheme.genus k C = 1 →
    Smooth (C ↘ Spec (.of k)) →
    ∃ (J : CommGrp (Over (Spec (.of k)))) (d : PointAction J.X (C.asOver (Spec (.of k)))),
      EllipticBase k J ∧ GeometricallyIntegral J.X.hom ∧ SimplyTransitive d

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
  {E : CommGrp (Over (Spec (.of k)))}

theorem smooth_geometrically_integral
    (co : Function.Bijective (baseRingToGlobalSections k C)) (sm : Smooth (C ↘ Spec (.of k))) :
    GeometricallyIntegral (C ↘ Spec (.of k)) := by
  have := Scheme.IsCurveOver.isNoetherian k C
  have : TauCeti.AlgebraicGeometry.IsRegular C :=
    ⟨isRegularLocalRing_stalk_of_smooth (C ↘ Spec (.of k))⟩
  have : GeometricallyIrreducible (C.fromSpecStalk (genericPoint C) ≫ (C ↘ Spec (.of k))) := by
    rw [Scheme.fromSpecStalk_genericPoint_comp_over]
    exact field_irreducible (exact_constants co)
  have := GeometricallyIrreducible.of_comp_isDominant (C.fromSpecStalk (genericPoint C))
    (C ↘ Spec (.of k))
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

theorem jacobian_action (th : GenusOneActions k) (ell : EllipticBase k E)
    (co : Function.Bijective (baseRingToGlobalSections k C)) (gen : Scheme.genus k C = 1)
    (sm : Smooth (C ↘ Spec (.of k))) (a : C.asOver (Spec (.of k)) ⟶ E.X)
    (nc : ¬ (Set.range a.left).Subsingleton) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (Translation a (multiply E n)) := by
  obtain ⟨J, d, cj, gi, trans⟩ := th co gen sm
  let _ : J.X.left.Over (Spec (.of k)) := ⟨J.X.hom⟩
  let _ : E.X.left.Over (Spec (.of k)) := ⟨E.X.hom⟩
  have := cj.choose
  have := ell.choose
  have : IsProper J.X.hom := inferInstanceAs (IsProper (J.X.left ↘ Spec (.of k)))
  have : IsProper E.X.hom := inferInstanceAs (IsProper (E.X.left ↘ Spec (.of k)))
  have : IsProper (C.asOver (Spec (.of k))).hom := inferInstanceAs (IsProper (C ↘ Spec (.of k)))
  have : GeometricallyIntegral (C.asOver (Spec (.of k))).hom :=
    smooth_geometrically_integral (k := k) (C := C) co sm
  obtain ⟨f, hf⟩ := d.hom_of_rigidity a
  have dom := d.dominant_of_transitive trans a nc f hf
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
  exact d.through_dual ell a f (dominant_isogeny cj ell f dom) hf

end Surfaces.Eff
