/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Intersection
public import Surfaces.Red.Models.Local.ContractionCriterion
public import Surfaces.Red.Models.ExceptionalCurves.Negativity

/-! # The exceptional correction on a minimal resolution is effective

An effective exceptional divisor with nonnegative intersection against every
exceptional component would meet a pulled-back divisor positively. Apply this
obstruction to a single prime, then to the negative part of the correction.
This works for a projective target without a hypothesis on its class group.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X Z : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {σ : X ⟶ Z} [IsModification σ] {D B : SchemeWeilDivisor X}

theorem pair_exceptional (supp : Exceptional.Supported σ D)
    {L : LineBundleClass Z} (rep : h.line B = pullback σ L) :
    h.pairing D B = 0 := by
  rw [expand_left]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hz : row h i B = 0 := (Exceptional.contracted (σ := σ) ⟨i, supp i hi⟩).zero rep
  rw [hz, mul_zero]

variable [IsNoetherian Z] (amp : ∃ a : LineBundleClass Z, a.IsAmple)

include amp in
theorem exceptional_zero (supp : Exceptional.Supported σ D) (eff : ∀ i, 0 ≤ D i)
    (nef : ∀ i ∈ D.support, 0 ≤ row h i D) : D = 0 := by
  have pos (i) : 0 ≤ row h i D := by
    by_cases hi : i ∈ D.support
    · exact nef i hi
    exact away_nonneg h eff (Finsupp.notMem_support_iff.mp hi)
  by_contra ne
  obtain ⟨H, -, -, hh⟩ := h.positive_section
  obtain ⟨A, b, ha, rep⟩ := effective_twist h σ amp (h.line H)⁻¹
  have hz := pair_exceptional h supp (show h.line (H + A) = pullback σ b by
    rw [h.line_add, rep, mul_inv_cancel_left])
  rw [map_add, h.pairing_comm D A] at hz
  exact (add_pos_of_pos_of_nonneg (pair_pos h eff ne hh) (pair_nonneg h ha pos)).ne' hz

include amp in
theorem exceptional_neg {i : CodimensionOnePoint X} (closed : IsClosed {σ (i : X)}) :
    h.entry i i < 0 := by
  classical
  by_contra! nonneg
  let E : SchemeWeilDivisor X := Finsupp.single i 1
  have supp : E.support = {i} := Finsupp.support_single _ one_ne_zero
  have exc : Exceptional.Supported σ E := by
    simpa [Exceptional.Supported, supp]
  have zero := exceptional_zero h amp exc
    (Finsupp.le_def.mp (Finsupp.single_nonneg.mpr zero_le_one))
    (by simpa [supp, row, E, h.pairing_single])
  exact (Finsupp.single_ne_zero.mpr one_ne_zero) zero

include amp in
theorem exceptional_effective (supp : Exceptional.Supported σ D)
    (low : ∀ i ∈ D.support, row h i D ≤ 0) (i : CodimensionOnePoint X) : 0 ≤ D i := by
  have pm (j) : D⁺ j = max (D j) 0 := by rw [posPart_def, Finsupp.sup_apply]; rfl
  have nm (j) : D⁻ j = max (-D j) 0 := by
    rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply]; rfl
  have neg (j) (hj : j ∈ D⁻.support) : D j < 0 := by
    have nz := Finsupp.mem_support_iff.mp hj
    rw [nm] at nz
    omega
  have zero : D⁻ = 0 := by
    apply exceptional_zero h amp (σ := σ)
    · exact fun j hj ↦ supp j (Finsupp.mem_support_iff.mpr (neg j hj).ne)
    · intro j
      rw [nm]
      exact le_max_right _ _
    · intro j hj
      have lt := neg j hj
      have le := low j (Finsupp.mem_support_iff.mpr lt.ne)
      have nn := away_nonneg h (A := D⁺) (fun a ↦ by rw [pm]; exact le_max_right _ _)
        (i := j) (by rw [pm, max_eq_right lt.le])
      rw [← posPart_sub_negPart D, map_sub] at le
      omega
  simpa [zero] using (show 0 ≤ D⁻ i + D i by rw [nm]; omega)

variable {base : Z ⟶ Spec (.of k)} {A : Desingularization base}
  {K E : SchemeWeilDivisor A.Y} {ω : InvertibleSheaf A.Y}

include amp in
theorem minimal_rows (m : A.Minimal) (can : IsCanonical k A.Y ω) (rep : A.regular.line K = mk ω)
    (i : CodimensionOnePoint A.Y) (hi : IsClosed {A.σ (i : A.Y)}) :
    0 ≤ row A.regular i K :=
  minimal_degree (A.regular.serreTheory can rep) i
    (exceptional_neg A.regular amp hi) (m.no_first_kind i hi)

include amp in
theorem correction_effective (m : A.Minimal) (can : IsCanonical k A.Y ω)
    (supp : Exceptional.Supported A.σ E) {L : LineBundleClass Z}
    (rep : mk ω * A.regular.line E = pullback A.σ L) : ∀ i, 0 ≤ E i := by
  obtain ⟨K, hk⟩ := A.regular.line_surjective (mk ω)
  apply exceptional_effective A.regular amp supp
  intro i hi
  have le := minimal_rows amp m can hk i (supp i hi)
  have eq : row A.regular i (K + E) = 0 :=
    (Exceptional.contracted (σ := A.σ) ⟨i, supp i hi⟩).zero (M := L)
      (by rw [A.regular.line_add, hk, rep])
  rw [map_add] at eq
  omega

end Surfaces.Eff
