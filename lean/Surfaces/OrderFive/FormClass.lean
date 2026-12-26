/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.QuotientGrid
import OrderFive.FormSections

/-! # A nonzero class of absolute top forms -/

open Red61 Red61.Fields Red61.Charts Red61.Contraction Red61.AffineGluing
open Red61.LocalCoordinates Eff SurfaceLib.LineBundle
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.OrderFive.Weight

noncomputable section
set_option backward.isDefEq.respectTransparency false


private local instance : CommRing S.functionField :=
  (inferInstance : Field S.functionField).toCommRing
private local instance : CommRing Y.functionField :=
  (inferInstance : Field Y.functionField).toCommRing
private local instance : Algebra ell S.functionField := functionFieldAlgebra ell sToBase
private local instance : Algebra ell Y.functionField := functionFieldAlgebra ell yToBase

open Residue ProductTrace

theorem section_of_regular (V : S.Opens) [Nonempty V] (z : L)
    (h : ∀ x ∈ V, z ∈ (sf x).range) : ∃ r, rat V r = z := by
  obtain ⟨r, hr⟩ := Scheme.exists_germToFunctionField_eq_of_forall_mem_range
    (U := V) (f := sFunctionFieldEquiv.symm z) (by
      intro x hx
      obtain ⟨a, ha⟩ := h x hx
      exact ⟨a, sFunctionFieldEquiv.toEquiv.eq_symm_apply.mpr ha⟩)
  exact ⟨r, (congrArg sFunctionFieldEquiv hr).trans (sFunctionFieldEquiv.apply_symm_apply _)⟩

theorem germ_regular {V : S.Opens} [Nonempty V] (r : Γ(S, V)) (x : S) (hx : x ∈ V) :
    rat V r ∈ (sf x).range := ⟨_, rat_germ hx r⟩

def residue : Γ(yTop, torus) →+ ell :=
  edgeRes.comp (atPoint torus (genericPoint Y) (Scheme.genericPoint_mem torus))

theorem class_exists : ∃ t, residue t ≠ 0 := by
  obtain ⟨r, hr⟩ := readEquiv.surjective (⟨witness, witness_mem⟩ : B)
  have eq : rat center r = witness := (rat_read r).trans (congrArg Subtype.val hr)
  obtain ⟨t, ht⟩ := lift_value torus witness (by
    intro y hy
    obtain ⟨x, rfl⟩ := rho_homeomorph.surjective y
    refine realize x _ invariant ?_
    rw [← eq]
    exact germ_regular r x (pre_torus.le hy))
  refine ⟨t, ?_⟩
  rw [residue, AddMonoidHom.comp_apply, ht]
  exact witness_res

theorem zero_side {i j : Fin 4} (side : Side i j) {V : Y.Opens} (hv : chart i ⊓ chart j ≤ V)
    (inc : torus ≤ V) (s : Γ(yTop, V)) :
    residue (ProductTrace.restrict yTop inc s) = 0 := by
  let y := genericPoint Y
  have hy : y ∈ torus := Scheme.genericPoint_mem torus
  let z := atPoint V y (inc hy) s
  have e : atPoint torus y hy (ProductTrace.restrict yTop inc s) = z :=
    congrArg (val y) (RationalLine.germ_res' yTop.val (homOfLE inc) y hy s)
  change edgeRes (atPoint torus y hy _) = 0
  rw [e]
  have l : center ≤ rho ⁻¹ᵁ V := pre_torus.ge.trans (rho.preimage_mono inc)
  have : Nonempty (rho ⁻¹ᵁ V) := ⟨⟨_, l (Scheme.genericPoint_mem center)⟩⟩
  obtain ⟨r, hr⟩ := section_of_regular (rho ⁻¹ᵁ V) z (by
    intro x hx
    rw [show z = atPoint V (rho x) hx s from same V _ _ _ _ s]
    exact regular_val _ _)
  rw [← hr, ← rat_res l, rat_read]
  apply side
  exact read_side i j _ (by
    rw [← pre_chart, ← pre_chart, ← Scheme.Hom.preimage_inf]
    exact rho.preimage_mono hv) l r

theorem top : Nontrivial (Cohomology yTop 2) := by
  have := presentation
  obtain ⟨s, hs⟩ := class_exists
  refine ⟨_, 0, fun h ↦ hs (row.twice_kernel yTop col residue
    (col.inside_onto _ (c0.symm ▸ aff 0) (c1.symm ▸ aff 1))
    (col.inside_onto _ (c3.symm ▸ aff 3) (c2.symm ▸ aff 2)) ?_ ?_ s h)⟩
  · rintro W i (rfl|rfl) x
    · apply zero_side side01 _ _ x
      rw [PairCover.cell, c0, c1]
    · apply zero_side side23 _ _ x
      rw [PairCover.cell, c3, c2, inf_comm]
  · rintro W i (rfl|rfl) x
    · apply zero_side side03 _ _ x
      rw [PairCover.both, inf_inf_distrib_right, c0, c3]
    · apply zero_side side12 _ _ x
      rw [PairCover.both, inf_inf_distrib_right, c1, c2]

end
end Surfaces.Eff.OrderFive.Weight
