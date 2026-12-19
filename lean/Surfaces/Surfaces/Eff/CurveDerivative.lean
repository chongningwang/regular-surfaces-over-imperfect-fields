/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DifferentialUnit
public import Surfaces.Eff.GermFrame
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Canonical
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank

/-! # A nowhere vanishing derivation on a smooth curve of genus one

The dual of a global differential spans the derivations of the
function field. At each point it takes a regular function to a unit.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open KaehlerDifferential Scheme.Modules Retraction

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]

theorem differential_frame [IsNormalScheme C] [Smooth (C ↘ Spec (.of k))]
    (c : Function.Bijective (baseRingToGlobalSections k C)) (one : Scheme.genus k C = 1)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C (C.relativeDifferentials k)] :
    ∃ s : Γ(C.relativeDifferentials k, ⊤), s ≠ 0 ∧
      ∀ x : C, ∀ w : (C.relativeDifferentials k).presheaf.stalk x,
        ∃ a : C.presheaf.stalk x,
          a • (C.relativeDifferentials k).presheaf.germ ⊤ x trivial s = w := by
  have := Scheme.IsCurveOver.isNoetherian k C
  have := Scheme.IsSeparated.of_isSeparated (C ↘ Spec (.of k))
  have (y : CodimensionOnePoint C) : IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ y.property
  have vf := Scheme.IsCurveOver.valuativeCriterion_existence k C
  have dim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := C)
  have funField := Scheme.IsCurveOver.isFunctionField (k := k) (X := C)
  let L : InvertibleSheaf C := ⟨C.relativeDifferentials k, inferInstance⟩
  have deg : LineBundleClass.eulerDegree k (mk L) = 0 := by
    rw [eulerDegree_mk]
    exact (eulerDegree_relativeDifferentials funField (exact_constants c) dim vf).trans (by
      rw [one]; norm_num)
  have pos := finrank_cohomology_zero_relativeDifferentials funField (exact_constants c) dim vf
  rw [one, finrank_cohomology_zero_eq_finrank_globalSections] at pos
  have : Nontrivial Γ(L.obj, ⊤) := Module.nontrivial_of_finrank_pos (pos.symm ▸ Nat.one_pos)
  obtain ⟨s, ns⟩ := exists_ne (0 : Γ(L.obj, ⊤))
  obtain ⟨t, gen, nt⟩ := global_frame (degree_zero_section deg s ns)
  exact ⟨t, nt, gen.stalk_span⟩

theorem curve_derivative [IsNormalScheme C] [Smooth (C ↘ Spec (.of k))]
    (c : Function.Bijective (baseRingToGlobalSections k C)) (one : Scheme.genus k C = 1) :
    ∃ δ : Derivation k C.functionField C.functionField,
      (∀ d : Derivation k C.functionField C.functionField, ∃ a : C.functionField, d = a • δ) ∧
      ∀ x : C, ∃ z ∈ curveRing x, δ z ≠ 0 ∧ (δ z)⁻¹ ∈ curveRing x := by
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq _ (by
      simpa using Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k)
  have := isInvertible_relativeDifferentials k (X := C)
  obtain ⟨s, ns, span⟩ := differential_frame c one
  let η := rationalDifferential k ⊤ s
  have ne : η ≠ 0 := (map_ne_zero_iff _ (rationalDifferential_injective k ⊤)).mpr ns
  obtain ⟨δ, hd, eq⟩ := differential_coordinate η ne
    (finrank_kaehlerDifferential_functionField_of_isInvertible k)
  refine ⟨δ, hd, fun x ↦ ?_⟩
  let e := C.relativeDifferentialsStalkEquiv k x
  let g := (C.relativeDifferentials k).presheaf.germ ⊤ x trivial s
  have zero : e g ≠ 0 := by
    intro h
    have a := (map_eq_zero_iff e e.injective).mp h
    exact ne ((rationalDifferentialStalk_germ k x trivial s).symm.trans
      ((congrArg (rationalDifferentialStalk k x) a).trans (map_zero _)))
  have sp (w) : ∃ a : C.presheaf.stalk x, a • e g = w := by
    obtain ⟨a, ha⟩ := span x (e.symm w)
    exact ⟨a, (e.map_smul a g).symm.trans
      ((congrArg e ha).trans (e.apply_symm_apply w))⟩
  obtain ⟨a, u, unit, de⟩ := differential_unit (e g) zero sp
  let q := algebraMap (C.presheaf.stalk x) C.functionField
  have val : δ (q a) = q u := by
    apply eq
    rw [← rationalDifferentialStalk_symm_D, de, _root_.map_smul]
    change rationalDifferentialStalk k x (u • e.symm (e g)) = _
    rw [LinearEquiv.symm_apply_apply, _root_.map_smul]
    exact congrArg (u • ·) (rationalDifferentialStalk_germ k x trivial s)
  refine ⟨q a, ⟨a, rfl⟩, ?_⟩
  rw [val]
  obtain ⟨v, hv⟩ := unit.exists_right_inv
  exact ⟨(unit.map q).ne_zero, v, (inv_eq_of_mul_eq_one_right
    (show q u * q v = 1 by rw [← map_mul, hv, map_one])).symm⟩

end Surfaces.Eff
