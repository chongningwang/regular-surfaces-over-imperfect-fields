/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.LineFibers
public import Surfaces.Red.Models.Contractions.Blowdown
public import Surfaces.Red.Intersection.FiberTwist
public import Surfaces.Red.Duality.Serre

/-! # Descent of fiber-degree-zero divisors along a projective line ruling -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass Scheme.IdealSheafData

namespace Surfaces.Red.ProjectiveLineFibers

open RegularSurface

universe u

variable {k : Type u} [Field k] {X B : Scheme.{u}} [X.Over (Spec (.of k))]
    [B.Over (Spec (.of k))] [B.IsCurveOver k] {g : X ⟶ B} [IsProper g]
    (fib : ProjectiveLineFibers g) (h : RegularSurface k X)
    (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))
    {b : B} {t : CodimensionOnePoint X} {D K : SchemeWeilDivisor X}

omit [B.IsCurveOver k] [IsProper g] in
private theorem center (supp : ((prime t).support : Set X) = g ⁻¹' {b}) : g t = b := by
  have m : (t : X) ∈ ((prime t).support : Set X) := (prime_contains t t).mpr rfl
  rw [supp] at m
  exact m

/-- A horizontal prime meets every closed fiber, by properness. -/
theorem closed_of_orthogonal (cl : IsClosed {b})
    (supp : ((prime t).support : Set X) = g ⁻¹' {b}) (i : CodimensionOnePoint X)
    (zero : h.entry t i = 0) : IsClosed {g (i : X)} := by
  by_cases eq : i = t
  · rwa [eq, center supp]
  apply Scheme.isClosed_singleton_of_ne_genericPoint
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  intro dom
  let f := (prime i).subschemeι ≫ g
  have : IsDominant f := isDominant_iff_genericPoint_eq.mpr (by
    simpa only [f, Scheme.Hom.comp_apply, prime,
      subschemeι_genericPoint_vanishingIdeal_closure_singleton] using dom)
  have onto := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  obtain ⟨x, hx⟩ := onto.surj b
  have pos : 0 < h.entry i t := by
    apply (h.entry_incidence eq).2.2.mpr
    refine ⟨x, ?_⟩
    change (prime i).subschemeι x ∈ ((prime t).support : Set X)
    rw [supp]
    exact hx
  rw [h.entry_comm, zero] at pos
  exact lt_irrefl _ pos

variable [IsNormalScheme B]

omit [IsProper g] in
include fib base in
/-- Every vertical prime is a whole reduced fiber. Hence a signed sum of
vertical primes is the pullback of a line bundle on the curve. -/
theorem vertical_class (vert : ∀ i ∈ D.support, IsClosed {g (i : X)}) :
    h.line D ∈ (pullbackHom g).range := by
  unfold line
  apply Subgroup.prod_mem
  intro i hi
  apply Subgroup.zpow_mem
  obtain ⟨j, L, supp, rep, -⟩ := fib.fiber_class h base (vert i hi)
  have eq : i = j := by
    apply (prime_contains i j).mp
    change (i : X) ∈ ((prime j).support : Set X)
    rw [supp]
    exact rfl
  rw [← h.line_prime, eq]
  exact ⟨L, by simpa only [pullbackHom_apply] using rep.symm⟩

include fib base in
/-- Degree zero on one closed fiber suffices for descent. -/
theorem descend (serre : h.SerreTheory K) (cl : IsClosed {b})
    (supp : ((prime t).support : Set X) = g ⁻¹' {b})
    (sq : h.entry t t = 0) (neg : row h t K < 0) (zero : row h t D = 0) :
    ∃ L, h.line D = pullback g L := by
  obtain ⟨n, E, eq, orth⟩ := h.effective_twist serre sq neg zero
  have img := fib.vertical_class h base (D := E)
    (fun i hi ↦ closed_of_orthogonal h cl supp i (orth i hi))
  have ft := fib.vertical_class h base (D := Finsupp.single t 1) (by
    intro i hi
    have e := Finset.mem_singleton.mp (Finsupp.support_single_subset hi)
    rwa [e, center supp])
  rw [eq, h.line_add, h.line_nsmul] at img
  have inv := (pullbackHom g).range.inv_mem ((pullbackHom g).range.pow_mem ft n)
  have mem := (pullbackHom g).range.mul_mem img inv
  rw [mul_inv_cancel_right] at mem
  obtain ⟨L, rep⟩ := mem
  exact ⟨L, by simpa only [pullbackHom_apply] using rep.symm⟩

include fib base in
/-- Adjunction gives K · F = -2 [κ(b) : k] and the section meets F with
degree [κ(b) : k]. Thus K + 2S descends without any assumption on K². -/
theorem canonical_twist (serre : h.SerreTheory K) (S : CodimensionOnePoint X)
    (section_iso : IsIso ((prime S).subschemeι ≫ g)) :
    ∃ L, h.line (K + (2 : ℕ) • Finsupp.single S 1) = pullback g L := by
  have := Scheme.IsCurveOver.isNoetherian k B
  obtain ⟨b, _, cl⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := B))
  obtain ⟨t, L, supp, rep, deg, gen⟩ := fib.fiber_class h base cl
  have sq : h.entry t t = 0 := by
    have z := (contracted_of_closed g t (by rwa [center supp])).zero rep
    simpa only [row, pairing_single, one_mul] using z
  have adj := serre.adjunction t
  rw [gen, sq, add_zero, Nat.cast_zero, mul_zero, zero_sub] at adj
  have neg : row h t K < 0 := by rw [adj]; have := h.weight_positive t; omega
  apply fib.descend h base serre cl supp sq neg
  have st : row h t (Finsupp.single S 1) = weight k t := by
    let _ := curveOver k S
    have over : ((prime S).subschemeι ≫ g) ≫ B ↘ Spec (.of k) =
        (prime S).subscheme ↘ Spec (.of k) := by
      rw [Category.assoc, base]
      rfl
    rw [row, h.pairing_comm, h.pairing_eq_degree, rep, intersectionNumber_pullback,
      intersectionNumber_def, eulerDegree_pullback_of_isIso _ over, deg]
  rw [two_smul, map_add, map_add, adj, st]
  ring

end Surfaces.Red.ProjectiveLineFibers
