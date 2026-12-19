/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Local.Conormal
public import Surfaces.Red.Models.Local.ConormalKernel

/-! # Two functions spanning the conormal image on a supporting chart -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]

open RegularSurface

/-- On a supporting chart, two functions span the restrictions of
functions vanishing on E, modulo sections vanishing to order at least two. -/
theorem first_order (h : RegularSurface k X) {i : CodimensionOnePoint X}
    (first : (prime i).IsExceptionalCurveOfFirstKind) {V : X.Opens}
    (chart : SupportingChart h i V) :
    let J := (prime i).sections V
    ∃ a ∈ J, ∃ b ∈ J, J ≤ Ideal.span {a, b} ⊔ ((prime i) ^ 2).sections V := by
  let I := prime i
  have sub : ⊤ ≤ I.subschemeι ⁻¹ᵁ V := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, inside⟩ := chart
    intro y _
    apply inside
    change I.subschemeι y ∈ (I.support : Set X)
    rw [← I.range_subschemeι]
    exact ⟨y, rfl⟩
  let _ : Field Γ(I.subscheme, ⊤) := first.isField_globalSections.toField
  have sur := chart_constants h first chart sub
  obtain ⟨a, b, pair⟩ := lift_two (σ := (I.subschemeι.appLE V ⊤ sub).hom) sur
    (I.subschemeι.pullbackSectionsLE I.sheaf V ⊤ sub) (conormal_rank h first)
  let F : Γ(I.sheaf, V) →ₗ[Γ(X, V)] Γ(X, V) :=
    { toFun := I.sheafι.app V
      map_add' := map_add _
      map_smul' := fun r s ↦ (Hom.app_smul I.sheafι r s).trans
        (unit_smul_eq_mul X V r (I.sheafι.app V s)) }
  refine ⟨F a, I.sheafι_app_mem V a, F b, I.sheafι_app_mem V b, ?_⟩
  intro z hz
  let s := I.sectionMk z hz
  have hs : F s = z := I.sheafι_app_sectionMk z hz
  obtain ⟨r, t, zero⟩ := pair s
  have mem : F (s - (r • a + t • b)) ∈ (I ^ 2).sections V :=
    conormal_kernel I first.isEffectiveCartier sub _ zero
  rw [map_sub, map_add, LinearMap.map_smul, LinearMap.map_smul, hs, smul_eq_mul,
    smul_eq_mul] at mem
  exact Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_pair.mpr ⟨r, t, rfl⟩, _, mem,
    add_sub_cancel _ _⟩

/-- Products always vanish to second order. The opposite inclusion is
the local multiplication problem on the supporting chart. -/
theorem square_le (I : X.IdealSheafData) (V : X.Opens) :
    I.sections V ^ 2 ≤ (I ^ 2).sections V := by
  rw [pow_two, pow_two]
  exact Ideal.mul_le.mpr fun _ a _ b ↦ Scheme.IdealSheafData.mul_mem_sections_mul a b

/-- Multiplication of the ideal of E on supporting charts suffices for
Castelnuovo's criterion. -/
theorem castelnuovo_of_square (h : RegularSurface k X)
    (square : ∀ i, (prime i).IsExceptionalCurveOfFirstKind → ∀ V, SupportingChart h i V →
      ((prime i) ^ 2).sections V ≤ (prime i).sections V ^ 2) : Castelnuovo k X := by
  apply castelnuovo h
  intro i first V chart
  obtain ⟨a, ha, b, hb, span⟩ := first_order h first chart
  exact ⟨a, ha, b, hb, span.trans (sup_le_sup_left (square i first V chart) _)⟩

end Surfaces.Red.LinearSystem
