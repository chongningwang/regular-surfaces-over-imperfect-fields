/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveSpace

/-! # Cohomology of a closed fiber on the genus-one ruling

The degree of the closed point is retained throughout. Contraction
gives the number of sections, and the Euler characteristic gives
vanishing of the middle cohomology.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules

variable {k : Type u} [Field k] {A : Model k} {r : NegativeRuling k A.X A.K}
  {D F H : SchemeWeilDivisor A.X}

theorem model_middle_symmetry (A : Model k) (D : SchemeWeilDivisor A.X) :
    A.regular.middle D = A.regular.middle (A.K - D) := by
  obtain ⟨L, e⟩ := mk_surjective (A.regular.line D)
  obtain ⟨N, eq⟩ := mk_surjective (A.regular.line (A.K - D))
  rw [A.regular.middle_eq L e, A.regular.middle_eq N eq,
    A.serre.dual L N (by rw [e, eq, ← A.regular.line_add, add_sub_cancel]) 1 (by decide)]

theorem NegativeRuling.h0 (r : NegativeRuling k A.X A.K)
    (pos : 0 ≤ fiberDegree r.g D) (L : InvertibleSheaf A.X)
    (e : A.regular.line D = LineBundleClass.mk L) :
    chi k (A.regular.line D) + A.regular.middle D =
      (Module.finrank k (Cohomology L.obj 0) : ℤ) := by
  obtain ⟨N, eq⟩ := mk_surjective (A.regular.line (A.K - D))
  have zero : Module.finrank k (Cohomology N.obj 0) = 0 := by
    by_contra nz
    obtain ⟨E, eff, a⟩ := A.regular.divisor_of_section N (Nat.pos_of_ne_zero nz)
    obtain ⟨F, M, line, s⟩ := r.full A.regular
    have deg := equal_fiberDegree A.regular r.base line s.positive (a.trans eq)
    rw [map_sub] at deg
    have := fiberDegree_nonneg r.g eff
    have := r.negative
    omega
  have dual := A.serre.dual L N
    (by rw [← e, eq, ← A.regular.line_add, add_sub_cancel]) 2 le_rfl
  rw [Nat.sub_self, zero] at dual
  rw [A.regular.middle_eq L e.symm, e, chi, eulerCharBelow_mk,
    Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_two, dual]
  simp

namespace FlatRuling

variable (a : FlatRuling A r) {j : CodimensionOnePoint r.B}
  (c : CurvePull A.regular r.g (primeDiv j) F)

include a

theorem sections_base (j : CodimensionOnePoint r.B) :
    (Module.finrank k (systemSpace k (primeDiv j)) : ℤ) = baseDegree k (primeDiv j) := by
  have one := a.exception.1
  rw [curve_system_high (r.base_constants A.regular) (by
    have := base_point_pos k j
    omega)]
  omega

include c

theorem fiber_euler : chi k (A.regular.line F) = baseDegree k (primeDiv j) := by
  have rr := A.regular.riemannRoch A.serre.bounds A.serre.dual F
  rw [a.exception.2.2, map_sub, c.projection r.base, c.vertical, A.regular.pairing_comm F A.K,
    c.projection r.base, r.degree A.serre] at rr
  omega

theorem fiber_vanish : A.regular.middle F = 0 := by
  let _ : ∀ t : CodimensionOnePoint r.B, IsDiscreteValuationRing (r.B.presheaf.stalk (t : r.B)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨M, rep, deg⟩ := c.rep
  obtain ⟨L, eq⟩ := mk_surjective M
  have d : InvertibleSheaf.eulerDegree k L = baseDegree k (primeDiv j) := by
    rw [← eulerDegree_mk, eq, deg]
  have one := a.exception.1
  rw [Scheme.genus_def] at one
  have rank := InvertibleSheaf.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus
    (Scheme.IsCurveOver.coheight_le_one (k := k)) (Scheme.IsCurveOver.isFunctionField (k := k))
    (exact_constants (r.base_constants A.regular)) L (by
      rw [d, one]
      have := base_point_pos k j
      omega)
  have h := r.h0 c.vertical.ge ((InvertibleSheaf.pullback r.g).obj L)
    (by rw [← pullback_mk, eq, rep])
  rw [contraction_h0 r.g r.base, rank, d, one, a.fiber_euler c] at h
  omega

end FlatRuling

end Surfaces.Eff
