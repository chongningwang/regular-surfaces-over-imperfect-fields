/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Statements
public import Surfaces.Red.Duality.Trace
public import Surfaces.Red.Duality.AffineKilling
public import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree

/-! # Maps between degree-zero line bundles

A nonzero homomorphism on an integral proper curve forces equality of
the two classes. This only needs degree zero for their difference.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Serre MonoidalCategory

variable {C : Scheme.{u}}

/-- Convert a morphism into a section of a specified representative of the difference. -/
theorem section_of_map {L M P : InvertibleSheaf C} (f : L.obj ⟶ M.obj) (ne : f ≠ 0)
    (eq : mk L * mk P = mk M) : ∃ s : Γ(P.obj, ⊤), s ≠ 0 := by
  obtain ⟨e⟩ := mk_eq_mk_iff.mp ((product_mk L P).trans eq)
  obtain ⟨s, hs⟩ := (Trace.multiply_bijective L P).2 (f ≫ e.inv)
  refine ⟨s, ?_⟩
  rintro rfl
  have h := Trace.multiply_add L P 0 0
  rw [add_zero] at h
  have hz := (add_left_cancel (h.symm.trans (add_zero _).symm))
  apply ne
  rw [← cancel_mono e.inv, Limits.zero_comp]
  exact hs.symm.trans hz

variable {k : Type u} [Field k] [C.Over (Spec (.of k))] [C.IsCurveOver k]

theorem degree_mul (L M : LineBundleClass C) :
    eulerDegree k (L * M) = eulerDegree k L + eulerDegree k M := by
  have dim := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k).le
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).mpr dim
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    k (X := C) dim
  exact eulerDegree_mul_of_isIntegral k L M

theorem degree_pow (L : LineBundleClass C) (n : ℕ) :
    eulerDegree k (L ^ n) = (n : ℤ) * eulerDegree k L := by
  induction n with
  | zero => simp [eulerDegree_one]
  | succ n ih => rw [pow_succ, degree_mul, ih, Nat.cast_succ, add_mul, one_mul]

theorem degree_inv (L : LineBundleClass C) :
    eulerDegree k (L⁻¹) = -eulerDegree k L := by
  have h := degree_mul (k := k) L L⁻¹
  rw [mul_inv_cancel, eulerDegree_one] at h
  omega

theorem degree_zero_section {P : InvertibleSheaf C} (deg : eulerDegree k (mk P) = 0)
    (s : Γ(P.obj, ⊤)) (ne : s ≠ 0) : mk P = 1 := by
  have dim := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k).le
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).mpr dim
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    k (X := C) dim
  rw [eulerDegree_mk] at deg
  exact (P.eulerDegree_eq_zero_iff_of_ne_zero k s ne).mp deg

theorem eq_of_degree_map {L M : InvertibleSheaf C} (f : L.obj ⟶ M.obj) (ne : f ≠ 0)
    (deg : eulerDegree k (mk L) = eulerDegree k (mk M)) : mk L = mk M := by
  obtain ⟨P, eq⟩ := mk_surjective ((mk L)⁻¹ * mk M)
  obtain ⟨s, nz⟩ := section_of_map (P := P) f ne (by rw [eq, mul_inv_cancel_left])
  have one := degree_zero_section (k := k) (P := P) (by
    rw [eq, degree_mul, degree_inv, deg, neg_add_cancel]) s nz
  exact inv_mul_eq_one.mp (eq.symm.trans one)

end Surfaces.Eff
