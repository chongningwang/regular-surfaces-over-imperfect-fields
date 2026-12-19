/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SquareZeroLift
public import Surfaces.Eff.GermFrame

/-! # The morphism of the pencil of a curve of square zero

The first section is nonvanishing on the curve. The second vanishes
exactly there. The ratios give a nonconstant morphism into a
one-dimensional projective space, with a standard chart pulling back
to the complement of the curve.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface LinearSystem Scheme.Modules MonoidalCategory
open Coordinates TauCeti.SymmetricAlgebra

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K : SchemeWeilDivisor X} {i : CodimensionOnePoint X}

theorem cut_open (I : X.IdealSheafData) (L : InvertibleSheaf X) (eff : I.IsEffectiveCartier)
    {V : X.Opens}
    (mem : V ∈ Set.range
      ((L.tensorProduct eff.toInvertibleSheaf).obj.nonvanishingLocus (U := ⊤))) :
    ∃ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s = V ⊓ outside I := by
  let e : (L.tensorProduct eff.toInvertibleSheaf).obj ≅ L.obj ⊗ I.sheaf :=
    L.tensorProductObjIso eff.toInvertibleSheaf ≪≫
      whiskerLeftIso L.obj (eqToIso eff.toInvertibleSheaf_obj)
  have := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso e
    (L.tensorProduct eff.toInvertibleSheaf).property
  rw [range_nonvanishingLocus_eq_of_iso e] at mem
  obtain ⟨t, ht⟩ := mem
  refine ⟨_, le_antisymm (le_inf ((locus_le _ _).trans ht.le) (avoids I L eff t)) ?_⟩
  rintro x ⟨hx, ho⟩
  exact locus_of_local_surj (inclusion I L) t x (ht.symm ▸ hx) _ ho (surj_outside I L)

theorem outside_section (h : RegularSurface k X) (i : CodimensionOnePoint X)
    (n : ℕ) (L : InvertibleSheaf X) (eq : mk L = h.line ((n + 1) • primeDiv i)) :
    ∃ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s = outside (prime i) := by
  have := h.integral
  induction n generalizing L with
  | zero =>
    have one : mk (L.tensorProduct (h.cartier i).toInvertibleSheaf) = 1 := by
      rw [mk_tensorProduct, eq, zero_add, one_smul, h.line_prime, inv_mul_cancel]
    obtain ⟨s, gen, -⟩ := global_frame one
    obtain ⟨s, e⟩ := cut_open (prime i) L (h.cartier i) (V := ⊤)
      ⟨s, top_unique gen⟩
    exact ⟨s, e.trans (top_inf_eq _)⟩
  | succ n ih =>
    have rep : mk (L.tensorProduct (h.cartier i).toInvertibleSheaf) =
        h.line ((n + 1) • primeDiv i) := by
      rw [mk_tensorProduct, eq, succ_nsmul, h.line_add, h.line_prime, inv_mul_cancel_right]
    obtain ⟨s, e⟩ := ih _ rep
    obtain ⟨t, a⟩ := cut_open (prime i) L (h.cartier i) ⟨s, e⟩
    exact ⟨t, a.trans (inf_idem _)⟩

theorem pencil_of_section {n : ℕ} {L : InvertibleSheaf X} {s : Γ(L.obj, ⊤)}
    (line : mk L = h.line ((n + 1) • primeDiv i))
    (gen : ((prime i).support : Set X) ⊆ L.obj.nonvanishingLocus s) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : X ⟶ Y) (U : Y.Opens),
      IsProper (Y ↘ Spec (.of k)) ∧ topologicalKrullDim Y + 1 ≤ 2 ∧
      f.IsOver (Spec (.of k)) ∧ f ⁻¹ᵁ U = outside (prime i) := by
  obtain ⟨t, e⟩ := outside_section h i n L line
  let J := Option PUnit.{u+1}
  let a : J → Γ(L.obj, ⊤) := fun j ↦ j.elim t (fun _ ↦ s)
  have cover : (⨆ j, L.obj.nonvanishingLocus (a j)) = ⊤ := by
    apply top_unique
    intro x _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    by_cases hx : x ∈ (prime i).support
    · exact ⟨some PUnit.unit, gen hx⟩
    exact ⟨none, show x ∈ L.obj.nonvanishingLocus t from e.symm ▸ hx⟩
  obtain ⟨R⟩ := ratios L a
  obtain ⟨f, over, pre⟩ := R.charts (k := k) cover
  refine ⟨space k J, inferInstance, f, Proj.basicOpen (grading k J) (coord k none),
    ?_, ?_, over, (pre none).trans e⟩
  · rw [over_eq_projToSpec]
    infer_instance
  simpa [J, Module.finrank_pi] using topologicalKrullDim_proj_add_one_le_finrank (J → k) k

theorem pencil (th : h.SerreTheory K) (sq : h.entry i i = 0) (neg : row h i K < 0) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : X ⟶ Y) (U : Y.Opens),
      IsProper (Y ↘ Spec (.of k)) ∧ topologicalKrullDim Y + 1 ≤ 2 ∧
      f.IsOver (Spec (.of k)) ∧ f ⁻¹ᵁ U = outside (prime i) := by
  obtain ⟨n, L, s, line, gen⟩ := multiple_lift th sq neg
  exact pencil_of_section line gen

end Surfaces.Eff
