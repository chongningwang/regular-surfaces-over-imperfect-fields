/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Restriction
public import Surfaces.Eff.DegreeZero

/-! # Adjunction at arithmetic genus one without smoothness

The last part of the cohomology sequence of a prime Cartier divisor,
together with surface duality, makes H¹ of the adjoint line nonzero. Its
Euler characteristic vanishes at genus one. Thus the adjoint line of degree
zero has a section and is trivial, even on a singular integral curve.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules MonoidalCategory

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K : SchemeWeilDivisor X} {i : CodimensionOnePoint X}

theorem ideal_h0_zero (h : RegularSurface k X) (i : CodimensionOnePoint X) :
    Module.finrank k (Cohomology (h.cartier i).toInvertibleSheaf.obj 0) = 0 := by
  by_contra ne
  obtain ⟨D, eff, rep⟩ := h.divisor_of_section _ (Nat.pos_of_ne_zero ne)
  obtain ⟨H, -, -, pos⟩ := h.positive_section
  have eq : h.line (primeDiv i + D) = h.line 0 := by
    rw [h.line_add, rep, h.line_prime, inv_mul_cancel, h.line_zero]
  have hz := h.pairing_congr eq H
  rw [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at hz
  exact (add_pos_of_pos_of_nonneg (pos i) (pair_nonneg h eff (fun j ↦ (pos j).le))).ne' hz

theorem adjoint_h1 (theory : h.SerreTheory K) (L : InvertibleSheaf X)
    (rep : mk L = h.line (K + primeDiv i)) :
    let _ := curveOver k i
    let P := (InvertibleSheaf.pullback (prime i).subschemeι).obj L
    0 < Module.finrank k (Cohomology P.obj 1) := by
  intro over P
  have := h.integral
  let I := prime i
  let M := (h.cartier i).toInvertibleSheaf
  let N := L.tensorProduct M
  have hn : mk L * mk M = h.line K := by
    rw [rep, h.line_add, h.line_prime, inv_mul_cancel_right]
  have n : Module.finrank k (Cohomology N.obj 2) = 1 := by
    have a : mk N * mk (InvertibleSheaf.trivial X) = h.line K := by
      rw [mk_tensorProduct, hn]
      exact mul_one _
    rw [theory.dual N _ a 2 (by decide), Nat.sub_self]
    exact finrank_cohomology_zero_trivial_eq_one_of_surjective k h.constants.2
  have l : Subsingleton (Cohomology L.obj 2) := by
    have := theory.finite L 2 (by decide)
    rw [← Module.finrank_zero_iff (R := k), theory.dual L M hn 2 (by decide), Nat.sub_self]
    exact ideal_h0_zero h i
  let a : N.obj ≅ L.obj ⊗ I.sheaf :=
    L.tensorProductObjIso M ≪≫ whiskerLeftIso L.obj (eqToIso (h.cartier i).toInvertibleSheaf_obj)
  let b : L.obj ⊗ SheafOfModules.unit X.ringCatSheaf ≅ L.obj :=
    eqToIso (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm) ≪≫ ρ_ L.obj
  have ex := I.shortExact_tensor_toPushforwardSubscheme L.obj
  have fa := (finiteDimensional_cohomology_congr k a 2).mp (theory.finite N 2 (by decide))
  have fb := (finiteDimensional_cohomology_congr k b 1).mpr (theory.finite L 1 (by decide))
  have fc : Module.Finite k (Cohomology (L.obj ⊗ I.pushforwardSubscheme) 1) :=
    @finite_cohomology_X₃ k _ X _ _ ex 1 2 rfl fb
      (inferInstanceAs (_root_.IsNoetherian k (Cohomology (L.obj ⊗ I.sheaf) 2)))
  have pos : 0 < Module.finrank k (Cohomology (L.obj ⊗ I.pushforwardSubscheme) 1) := by
    by_contra! h0
    have small := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
    have van : Subsingleton (Cohomology (L.obj ⊗ I.sheaf) 2) :=
      subsingleton_cohomology_X₁ ex 1 2 rfl small
      (cohomologyBaseLinearEquivOfIso k b 2).injective.subsingleton
    have : Subsingleton (Cohomology N.obj 2) :=
      (cohomologyBaseLinearEquivOfIso k a 2).injective.subsingleton
    rw [Module.finrank_zero_of_subsingleton] at n
    contradiction
  let E := (InvertibleSheaf.toFixedRankOne X).obj L
  have hE : E.obj.obj = L.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  rw [← hE, (cohomologyBaseLinearEquivOfIso k (I.tensorPushforwardSubschemeIso E.obj) 1).finrank_eq,
    FiniteLocallyFreeSheaf.pullback_obj_obj, hE, ← InvertibleSheaf.pullback_obj_obj,
    (I.subschemeι.cohomologyPushforwardBaseLinearEquiv k P.obj 1).finrank_eq] at pos
  exact pos

theorem adjoint_trivial (theory : h.SerreTheory K)
    (gen : (curveGenus k i : ℤ) = weight k i) :
    LineBundleClass.pullback (prime i).subschemeι (h.line (K + primeDiv i)) = 1 := by
  let _ := curveOver k i
  have := h.prime_curve i
  obtain ⟨L, rep⟩ := mk_surjective (h.line (K + primeDiv i))
  let P := (InvertibleSheaf.pullback (prime i).subschemeι).obj L
  have pos : 0 < Module.finrank k (Cohomology P.obj 1) := adjoint_h1 theory L rep
  have deg : LineBundleClass.eulerDegree k (mk P) = 0 := by
    change LineBundleClass.eulerDegree k
      (mk ((InvertibleSheaf.pullback (prime i).subschemeι).obj L)) = _
    rw [← pullback_mk, rep, ← intersectionNumber_def, ← h.pairing_eq_degree]
    change row h i _ = _
    rw [map_add, row_prime, theory.adjunction i, gen]
    ring
  have p : 0 < Module.finrank k (Cohomology P.obj 0) := by
    rw [eulerDegree_mk, InvertibleSheaf.eulerDegree_eq_finrank_sub] at deg
    change (Module.finrank k (Cohomology (InvertibleSheaf.trivial (prime i).subscheme).obj 1)
      : ℤ) = Module.finrank k
        (Cohomology (InvertibleSheaf.trivial (prime i).subscheme).obj 0) at gen
    omega
  rw [finrank_cohomology_zero_eq_finrank_globalSections] at p
  have : Nontrivial Γ(P.obj, ⊤) := Module.nontrivial_of_finrank_pos p
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ(P.obj, ⊤))
  rw [← rep, pullback_mk]
  exact degree_zero_section deg s hs

end Surfaces.Eff
