/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.VerticalCycle
public import Surfaces.Eff.DegreeTrace
public import Surfaces.Eff.IndexSection
public import Surfaces.Eff.Sections

/-! # Genus tests from a nontrivial numerically trivial bundle

For a contraction with negative canonical degree, the line descends to a
degree-zero line on the base. Trace then excludes genus-zero multisections
of degree prime to the characteristic.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules RegularSurface

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K : SchemeWeilDivisor X} {L : LineBundleClass X}
  {i : CodimensionOnePoint X}

theorem contracted_restriction {μ : X ⟶ Y} (c : Contracted μ i) (M : LineBundleClass Y) :
    LineBundleClass.pullback (prime i).subschemeι (LineBundleClass.pullback μ M) = 1 := by
  obtain ⟨T, g, j, eq, t, ht⟩ := c
  rw [pullback_comp, eq, ← pullback_comp,
    eq_one_of_forall_specializes ht (LineBundleClass.pullback j M), pullback_one]

namespace NegativeRuling

variable (r : NegativeRuling k X K) (th : h.SerreTheory K)

include r th

theorem base_degree (num : NumTrivial k X L) {M : LineBundleClass r.B}
    (eq : L = LineBundleClass.pullback r.g M) : eulerDegree k M = 0 := by
  obtain ⟨D, rep⟩ := h.line_surjective L
  have z := numTrivial_pair h (rep.symm ▸ num : NumTrivial k X (h.line D)) K
  rw [h.pairing_comm, fiber_pairing h r.base (rep.trans eq), r.degree th] at z
  omega

omit th in
theorem base_constants (h : RegularSurface k X) :
    Function.Bijective (baseRingToGlobalSections k r.B) := by
  have := h.integral
  exact descend_constants r.g r.base h.constants

theorem base_nonzero (num : NumTrivial k X L) (ne : L ≠ 1) :
    ¬ Subsingleton (Cohomology (unit r.B) 1) := by
  intro zero
  obtain ⟨M, eq⟩ := r.descent th num
  obtain ⟨P, rfl⟩ := mk_surjective M
  have deg := r.base_degree th num eq
  have van : Module.finrank k (Cohomology (InvertibleSheaf.trivial r.B).obj 1) = 0 :=
    Module.finrank_zero_iff.mpr (trivialCohomologyBaseLinearEquiv k r.B 1).toEquiv.subsingleton
  have pos : 0 < Module.finrank k (Cohomology P.obj 0) := by
    rw [eulerDegree_mk, InvertibleSheaf.eulerDegree_eq_finrank_sub,
      finrank_cohomology_zero_trivial_eq_one_of_surjective k (r.base_constants h).2, van] at deg
    omega
  rw [finrank_cohomology_zero_eq_finrank_globalSections] at pos
  have : Nontrivial Γ(P.obj, ⊤) := Module.nontrivial_of_finrank_pos pos
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ(P.obj, ⊤))
  exact ne (by rw [eq, degree_zero_section deg s hs, pullback_one])

theorem horizontal_genus (num : NumTrivial k X L) (ne : L ≠ 1)
    (nz : (horizontalDegree (onPrime r.g i) : k) ≠ 0) :
    weight k i ≤ (curveGenus k i : ℤ) := by
  let _ := curveOver k i
  have := h.prime_curve i
  have div := finrank_cohomology_zero_trivial_dvd_finrank_cohomology k
    (isField_of_universallyClosed k ((prime i).subscheme ↘ Spec (.of k)))
    (InvertibleSheaf.trivial (prime i).subscheme).obj 1
  apply Int.ofNat_le.mpr
  apply Nat.le_of_dvd _ div
  by_contra! low
  have : Subsingleton (Cohomology (InvertibleSheaf.trivial (prime i).subscheme).obj 1) :=
    Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero low)
  have van := (trivialCohomologyBaseLinearEquiv k (prime i).subscheme 1).symm.toEquiv.subsingleton
  have := horizontal_dominant (σ := onPrime r.g i)
    (Nat.pos_of_ne_zero fun z ↦ nz (by rw [z, Nat.cast_zero]))
  have e : onPrime r.g i ≫ r.B ↘ Spec (.of k) = (prime i).subscheme ↘ Spec (.of k) := by
    exact (Category.assoc _ _ _).trans (congrArg ((prime i).subschemeι ≫ ·) r.base)
  have := over_curve_finite (onPrime r.g i) e
  exact r.base_nonzero th num ne (cohomology_descent (onPrime r.g i) k e nz van)

theorem nonexceptional_section {μ : X ⟶ Y} [IsModification μ] {M : LineBundleClass Y}
    (num : NumTrivial k X (LineBundleClass.pullback μ M))
    (ne : LineBundleClass.pullback μ M ≠ 1)
    (one : horizontalDegree (onPrime r.g i) = 1) : ¬ IsClosed {μ (i : X)} := by
  intro cl
  have d := horizontal_dominant (one.symm ▸ Nat.one_pos : 0 < horizontalDegree (onPrime r.g i))
  have eq := section_norm h r.base (r.descent th num) d (n := 1) (by
    rw [pow_one, contracted_restriction (Exceptional.contracted (σ := μ) ⟨i, cl⟩)])
  rw [one, one_mul, pow_one] at eq
  exact ne eq

end NegativeRuling

end Surfaces.Eff
