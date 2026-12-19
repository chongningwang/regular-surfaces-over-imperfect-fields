/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Projective.ProjectiveImage
public import Surfaces.Red.Models.Projective.Cutting
public import Surfaces.Red.Models.ExceptionalCurves.Castelnuovo
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! # Projective contraction of a curve of the first kind -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]

open RegularSurface Ample AlgebraicGeometry.Scheme.IdealSheafData

theorem prime_mem (i : CodimensionOnePoint X) (x : X) :
    x ∈ (prime i).support ↔ (i : X) ⤳ x := by
  change x ∈ ((prime i).support : Set X) ↔ _
  rw [prime, coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk,
    specializes_iff_mem_closure]

variable (h : RegularSurface k X) {i : CodimensionOnePoint X}

/-- Choose the power of H first, then lift the affine coordinates by
multiplying with the section of mdE. -/
theorem coordinates (H : SchemeWeilDivisor X) (d : ℕ) (hd : 0 < d)
    (amp : (h.line H).IsAmple) (N : ℕ) :
    ∃ (m : ℕ) (L : InvertibleSheaf X) (J : Type u) (_ : Fintype J) (t : J → Γ(L.obj, ⊤)),
      N ≤ m ∧ mk L = h.line (m • (H + d • Finsupp.single i 1)) ∧
      (∀ j, IsAffineOpen (L.obj.nonvanishingLocus (t j))) ∧
      ∀ x : X, x ∉ (prime i).support ↔ ∃ j, x ∈ L.obj.nonvanishingLocus (t j) := by
  obtain ⟨b, P, J, fin, s, hb, rep, cov, aff⟩ := common_exponent amp
  let n := N + 1
  let m := b * n
  have pos : 0 < n := Nat.succ_pos _
  have big : N ≤ m := (Nat.le_succ N).trans (Nat.le_mul_of_pos_left n hb)
  have md : 0 < m * d := mul_pos (mul_pos hb pos) hd
  obtain ⟨L, eq⟩ := mk_surjective (h.line (m • (H + d • Finsupp.single i 1)))
  let c := TauCeti.isEffectiveCartier_pow (h.cartier i) (m * d)
  have same : mk (L.tensorProduct c.toInvertibleSheaf) = mk (power P n) := by
    unfold c
    rw [mk_tensorProduct, mk_toInvertibleSheaf_pow (h.cartier i), eq, smul_add, smul_smul,
      h.line_add, h.line_nsmul, h.line_nsmul, h.line_prime, _root_.inv_pow,
      inv_mul_cancel_right, power_mk, rep, ← pow_mul]
  obtain ⟨e⟩ := mk_eq_mk_iff.mp same
  have mem (j : J) : P.obj.nonvanishingLocus (s j) ∈ Set.range
      ((L.tensorProduct c.toInvertibleSheaf).obj.nonvanishingLocus (U := ⊤)) := by
    have := Ample.inv_pow P n
    rw [range_nonvanishingLocus_eq_of_iso e]
    exact ⟨tensorPowSection (s j) n, power_locus P (s j) pos⟩
  choose t ht ha using fun j ↦ cut _ L c _ (aff j) (mem j)
  refine ⟨m, L, J, fin, t, big, eq, ha, fun x ↦ ?_⟩
  have out : outside (prime i ^ (m * d)) = outside (prime i) := by
    apply SetLike.ext'
    exact congrArg (fun Z : TopologicalSpace.Closeds X ↦ (Z : Set X)ᶜ)
      ((prime i).support_pow _ md.ne')
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (cov.ge (show x ∈ ⊤ from trivial))
    exact ⟨j, by rw [ht, out]; exact ⟨hj, hx⟩⟩
  · rintro ⟨j, hj⟩
    rw [ht, out] at hj
    exact hj.2

/-- The chart around the exceptional fibre comes from a supporting divisor.
Retain the divisor and its multiple for use in section calculations. -/
@[expose] def SupportingChart (h : RegularSurface k X) (i : CodimensionOnePoint X)
    (V : X.Opens) : Prop :=
  ∃ (H : SchemeWeilDivisor X) (d m : ℕ) (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)),
    (h.line H).IsAmple ∧ 0 < d ∧ 1 < m * d ∧ row h i (H + d • Finsupp.single i 1) = 0 ∧
    mk L = h.line (m • (H + d • Finsupp.single i 1)) ∧
    V = L.obj.nonvanishingLocus s ∧ ((prime i).support : Set X) ⊆ V

/-- Construct the contraction and identify the preimage of its affine chart. -/
theorem contract_chart (first : (prime i).IsExceptionalCurveOfFirstKind) :
    ∃ B : Image k (prime i) (i : X), SupportingChart h i (B.f ⁻¹ᵁ B.W) := by
  obtain ⟨H, d, amp, hd, zero, _, _, high⟩ := h.supporting_powers first
  obtain ⟨N, bound⟩ := eventually_atTop.mp high
  obtain ⟨m, L, J, fin, t, big, rep, aff, cov⟩ := coordinates (i := i) h H d hd amp N
  obtain ⟨md, lifts⟩ := bound m big
  obtain ⟨sur, _, triv⟩ := lifts 0 (by omega) L (by rwa [zero_smul, sub_zero])
  obtain ⟨s, gen⟩ := lifting_section (prime i) L (triv rfl) sur
  obtain ⟨B, chart⟩ := project h (prime i) i ((prime_mem i i).mpr (specializes_refl _))
      first.isField_globalSections L s gen t aff cov
  exact ⟨B, H, d, m, L, s, amp, hd, md, zero, rep, chart, chart.symm ▸ gen⟩

include h in
/-- The projective contraction with its exact set-theoretic fibre,
its isomorphism off the exceptional curve, and an affine image chart. -/
theorem contract (first : (prime i).IsExceptionalCurveOfFirstKind) :
    Nonempty (Image k (prime i) (i : X)) :=
  (contract_chart h first).nonempty

end Surfaces.Red.LinearSystem
