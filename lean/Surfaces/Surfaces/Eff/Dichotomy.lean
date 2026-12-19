/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NormalInputs

/-! # Rationality or crepancy over an algebraically closed field

The general fiber of a ruling over a curve without rational curves misses
the correction. Its canonical degree, computed by adjunction, gives the
contradiction in Proposition geo-normal-alb.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X Z : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : RegularSurface k X) {D E : SchemeWeilDivisor X}

theorem entry_zero {i j : CodimensionOnePoint X}
    (disj : ∀ x ∈ (prime i).support, x ∉ (prime j).support) : h.entry i j = 0 := by
  have ne : i ≠ j := by
    rintro rfl
    have mem := (LinearSystem.prime_mem i i).mpr (specializes_refl _)
    exact disj i mem mem
  obtain ⟨-, nn, meet⟩ := h.entry_incidence ne
  refine le_antisymm (le_of_not_gt fun pos ↦ ?_) nn
  obtain ⟨x, hx⟩ := meet.mp pos
  exact disj _ (show (prime i).subschemeι x ∈ ((prime i).support : Set X) by
    rw [← (prime i).range_subschemeι]
    exact ⟨x, rfl⟩) hx

theorem ruling_impossible {β : Z ⟶ Spec (.of k)} {μ : X ⟶ Z}
    (comm : μ ≫ β = X ↘ Spec (.of k)) (factors : ContractsRationally β μ)
    (supp : Exceptional.Supported μ E) (theory : h.SerreTheory D)
    (num : NumTrivial k X (h.line (D + E))) : ¬ Ruling k X h := by
  classical
  rintro ⟨B, π, f, no, hf, many⟩
  have vertical := factors π no f (hf.trans comm.symm)
  obtain ⟨b, ⟨i, gen, sq, fibre⟩, out⟩ :=
    many.exists_notMem_finset (E.support.image (fun j : CodimensionOnePoint X ↦ f j))
  have zero : row h i E = 0 := by
    rw [row_eq_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have disj : h.entry j i = 0 := by
      apply entry_zero
      intro x hx hy
      have eq : μ x = μ (j : X) :=
        (((LinearSystem.prime_mem j x).mp hx).map μ.continuous).mem_closed (supp j hj) rfl
      exact out (Finset.mem_image.mpr ⟨j, hj, (vertical eq).symm.trans (fibre x hy)⟩)
    rw [disj, mul_zero]
  have adj := theory.adjunction i
  have pos := h.weight_positive i
  have flat := (numTrivial_rows h).mp num i
  rw [map_add, zero, add_zero] at flat
  rw [flat, gen, sq] at adj
  omega

variable {ω : InvertibleSheaf X}

theorem negative_canonical (rep : h.line D = mk ω)
    (eff : ∀ i, 0 ≤ E i) (ne : E ≠ 0) (num : NumTrivial k X (mk ω * h.line E)) :
    ∃ H, (h.line H).IsAmple ∧ h.pairing D H < 0 := by
  obtain ⟨H, amp, pos⟩ := ample_divisor h
  have hp := pair_pos h eff ne pos
  have hz := numTrivial_pair h (A := D + E) (by rw [h.line_add, rep]; exact num) H
  rw [map_add, LinearMap.add_apply] at hz
  exact ⟨H, amp, by omega⟩

variable [IsAlgClosed k] {base : Z ⟶ Spec (.of k)} {A : Desingularization base}

/-- For every signed exceptional correction giving the canonical pullback,
a minimal resolution is rational or that correction vanishes. -/
theorem rational_or_crepant [IsNoetherian Z] (amp : ∃ a : LineBundleClass Z, a.IsAmple)
    (classify : RuledClassification k) (minimal : A.Minimal)
    (factors : ContractsRationally base A.σ)
    {Ω : InvertibleSheaf A.Y} (can : IsCanonical k A.Y Ω)
    {F : SchemeWeilDivisor A.Y} (supp : Exceptional.Supported A.σ F)
    {L : LineBundleClass Z} (eq : mk Ω * A.regular.line F = pullback A.σ L)
    (n : NumTrivial k A.Y (pullback A.σ L)) :
    RationalSurface k A.Y ∨ F = 0 := by
  by_cases ne : F = 0
  · exact Or.inr ne
  have eff := correction_effective amp minimal can supp eq
  obtain ⟨D, hd⟩ := A.regular.line_surjective (mk Ω)
  obtain ⟨H, ha, neg⟩ := negative_canonical A.regular hd eff ne (eq.symm ▸ n)
  refine Or.inl ((classify A.regular Ω D H can hd ha neg).resolve_right ?_)
  apply ruling_impossible A.regular A.comm factors supp (A.regular.serreTheory can hd)
  rw [A.regular.line_add, hd, eq]
  exact n

end Surfaces.Eff
