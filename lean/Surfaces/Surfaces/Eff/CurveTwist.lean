/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.HorizontalGenus
public import TauCeti.AlgebraicGeometry.LineBundle.SerreDuality

/-! # Choosing a twist on the base curve

Riemann–Roch on whole fibers bounds the Euler characteristic by that of
the base. When its genus is at least two, the canonical line of the base
is a positive twist with nonzero first cohomology after pullback.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules

variable {k : Type u} [Field k] {X B : Scheme.{u}}
  [X.Over (Spec (.of k))] [B.Over (Spec (.of k))]
  {h : RegularSurface k X} {K D : SchemeWeilDivisor X} {L : LineBundleClass X}

theorem canonical_on_curve [B.IsCurveOver k] [IsNormalScheme B]
    (const : Function.Bijective (baseRingToGlobalSections k B)) :
    ∃ P : InvertibleSheaf B, InvertibleSheaf.eulerDegree k P = 2 * (Scheme.genus k B : ℤ) - 2 ∧
      Module.finrank k (Cohomology P.obj 0) = Scheme.genus k B := by
  have := Scheme.IsCurveOver.isNoetherian k B
  have (t : CodimensionOnePoint B) : IsDiscreteValuationRing (B.presheaf.stalk (t : B)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have ex := (UniversallyClosed.eq_valuativeCriterion.le _ _
    (B ↘ Spec (.of k)) inferInstance).1
  have dim := Scheme.IsCurveOver.coheight_le_one (X := B) (k := k)
  have field := Scheme.IsCurveOver.isFunctionField (X := B) (k := k)
  have closed := exact_constants const
  have := Scheme.IsSeparated.of_isSeparated (B ↘ Spec (.of k))
  exact ⟨InvertibleSheaf.canonicalBundle ex dim field closed,
    InvertibleSheaf.eulerDegree_canonicalBundle ex dim field closed,
    InvertibleSheaf.finrank_cohomology_zero_eq_genus_of_mk_eq_canonicalBundle
      ex dim field closed _ rfl⟩

namespace NegativeRuling

variable (r : NegativeRuling k X K) (th : h.SerreTheory K)

include r th

theorem chi_bound : chi k (1 : LineBundleClass X) ≤ 1 - (Scheme.genus k r.B : ℤ) := by
  obtain ⟨F, M, rep, f⟩ := r.full h
  let n := 2 * Scheme.genus k r.B + 1
  have hn : 2 * (Scheme.genus k r.B : ℤ) - 2 < n * eulerDegree k M := by
    have := le_mul_of_one_le_right (Int.natCast_nonneg n)
      (show 1 ≤ eulerDegree k M from f.positive)
    unfold n at *
    omega
  have upper := twist_upper h r.base th r.negative rep f.positive f.vertical n hn
  have rr := h.riemannRoch th.bounds th.dual (n • F)
  rw [map_nsmul h.pairing, LinearMap.smul_apply, nsmul_eq_mul, map_sub, map_nsmul,
    f.projection F, f.vertical, zero_mul, smul_zero, zero_sub, h.pairing_comm F K,
    f.projection K, r.degree th] at rr
  linarith

theorem positive_genus (num : NumTrivial k X L) (ne : L ≠ 1) : 0 < Scheme.genus k r.B := by
  by_contra! low
  rw [Scheme.genus_def] at low
  have : Subsingleton (Cohomology (InvertibleSheaf.trivial r.B).obj 1) :=
    Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero low)
  exact r.base_nonzero th num ne
    (trivialCohomologyBaseLinearEquiv k r.B 1).symm.toEquiv.subsingleton

theorem degree_on_base {P : LineBundleClass r.B} (rep : h.line D = LineBundleClass.pullback r.g P) :
    fiberDegree r.g D = 0 ∧ h.pairing K D = -2 * eulerDegree k P ∧
      h.pairing D D = 0 ∧ chi k (h.line D) = chi k (1 : LineBundleClass X) + eulerDegree k P := by
  obtain ⟨F, M, _, f⟩ := r.full h
  have z := f.projection D
  rw [h.pairing_comm, fiber_pairing h r.base rep, f.vertical, zero_mul] at z
  have d := (mul_eq_zero.mp z.symm).resolve_right f.positive.ne'
  have kd := fiber_pairing h r.base rep K
  rw [r.degree th] at kd
  have sq := fiber_pairing h r.base rep D
  rw [d, zero_mul] at sq
  have rr := h.riemannRoch th.bounds th.dual D
  rw [map_sub, sq, h.pairing_comm D K, kd] at rr
  exact ⟨d, kd, sq, by omega⟩

end NegativeRuling

end Surfaces.Eff
