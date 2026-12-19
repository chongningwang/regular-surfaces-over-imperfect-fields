/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.JacobianPole
public import Surfaces.Eff.CurveDerivative

/-! # The normal-bundle bound from the leading term of a Jacobian

The retraction supplies the tangential part of the calculation.
A parameter for the section contributes at most one additional
normal factor. No splitting of vector bundles is required.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Retraction DivisorFrame Scheme.Modules

variable {k : Type u} [Field k] {S : Scheme.{u}} [IsIntegral S] [IsNormalScheme S]
  [IsNoetherian S] {I : S.IdealSheafData} [I.subscheme.Over (Spec (.of k))]
  [I.subscheme.IsCurveOver k] [IsNormalScheme I.subscheme]
  [Smooth (I.subscheme ↘ Spec (.of k))] {m n : ℕ}

theorem symbol_normal_power (eff : I.IsEffectiveCartier)
    (codim : Order.coheight (I.subschemeι (genericPoint I.subscheme)) = 1)
    (r : S ⟶ I.subscheme) (sectionEq : I.subschemeι ≫ r = 𝟙 I.subscheme)
    (const : Function.Bijective (baseRingToGlobalSections k I.subscheme))
    (one : Scheme.genus k I.subscheme = 1)
    (deg : eulerDegree k (mk (pulled (eff := eff)))⁻¹ = 0)
    (J : MultiDerivation S.functionField n) (o : JacobianOrder J ⟨_, codim⟩ m)
    (away : ∀ x : I.subscheme, ∀ l : CodimensionOnePoint S, (l : S) ⤳ I.subschemeι x →
      (l : S) ≠ I.subschemeι (genericPoint I.subscheme) → JacobianOrder J l 0) :
    (mk (pulled (eff := eff)))⁻¹ ^ m = 1 ∨ (mk (pulled (eff := eff)))⁻¹ ^ (m + 1) = 1 := by
  obtain ⟨a, -⟩ := divisor_frame eff (genericPoint I.subscheme)
  let i := I.subschemeι
  let σ := sectionMap i r sectionEq
  let j := fieldMap i
  have ord := a.order codim
  have nt : a.parameter ≠ 0 := by
    intro h
    rw [h, map_zero, Scheme.ord_zero] at ord
    exact zero_ne_one ord
  obtain ⟨δ, span, regular⟩ := curve_derivative const one
  obtain ⟨d, c, de, nc, coeff⟩ := J.leading_power (residue i) j (fieldMap_injective i) σ
    (residue_section i r sectionEq) a.parameter a.zero a.divides δ span m
    (fun y ↦ o.remove_pole ord (j ∘ y) (fun l ↦ ⟨_, rfl⟩)) (o.attained ord)
  have pow := normal_power a nt deg d c nc (by
    intro b u hu x hx
    refine coeff (near i x) (curveRing x) u (by rw [hu]; exact b.regular x hx)
      (section_regular i r sectionEq x) (fun z ↦ ⟨algebraMap k _ z,
        (IsScalarTower.algebraMap_apply k (I.subscheme.presheaf.stalk x) _ z).symm⟩)
      (regular x) ?_
    rw [hu]
    exact b.scaled codim o x hx (away x))
  rcases de with rfl | rfl
  · exact .inl pow
  · exact .inr pow

end Surfaces.Eff
