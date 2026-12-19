/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Separable.Degrees
public import Surfaces.Red.Duality.Symmetry
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange

/-! # Comparing canonical bundles under extension of the ground field

Given canonical bundles on the two regular surfaces, top cohomology gives an
effective difference. Duality and flat base change give the same Euler
characteristics after twisting by classes from downstairs. The difference
therefore has degree zero against an ample class, so it vanishes.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red

universe u

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {ω : InvertibleSheaf X} (h : RegularSurface k X)

include h in
/-- An effective divisor orthogonal to an ample class vanishes. -/
theorem RegularSurface.effective_zero_of_ample {D H : SchemeWeilDivisor X}
    (eff : ∀ i, 0 ≤ D i) (amp : (h.line H).IsAmple) (eq : h.pairing D H = 0) : D = 0 := by
  by_contra ne
  have decomp : D = ∑ i ∈ D.support, D i • Finsupp.single i (1 : ℤ) := by
    simp only [Finsupp.smul_single, Int.zsmul_eq_mul, mul_one]
    exact (Finsupp.sum_single D).symm
  apply (ne_of_gt _ : h.pairing D H ≠ 0) eq
  rw [decomp, map_sum, LinearMap.sum_apply]
  refine Finset.sum_pos (fun i hi ↦ ?_) (Finsupp.support_nonempty_iff.mpr ne)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine mul_pos (lt_of_le_of_ne (eff i) (Finsupp.mem_support_iff.mp hi).symm) ?_
  let _ := curveOver k i
  have := h.prime_curve i
  rw [h.pairing_eq_degree]
  exact Ample.positive _ k amp

variable [Algebra k K] [Algebra.IsIntegral k K]
  (r : RegularSurface K (scalarExtension k X K))
  {η : InvertibleSheaf (scalarExtension k X K)}

include h r

/-- A canonical bundle on the extension has the class of the pullback of
any canonical bundle downstairs. Existence upstairs is the only duality input. -/
theorem RegularSurface.canonical_class_extension (can : IsCanonical k X ω)
    (dual : IsCanonical K (scalarExtension k X K) η) :
    LineBundleClass.mk η = pullback (scalarProjection k X K) (LineBundleClass.mk ω) := by
  let Y := scalarExtension k X K
  let g := scalarProjection k X K
  have := h.integral
  have := h.proper
  have := scalarProjection_integral K X (k := k)
  have : CompactSpace X := compactSpace_of_universallyClosed (X ↘ Spec (.of k))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  have sq : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := IsPullback.of_hasPullback _ _
  let L := (InvertibleSheaf.pullback g).obj ω
  obtain ⟨M, rep⟩ := mk_surjective ((LineBundleClass.mk L)⁻¹ * LineBundleClass.mk η)
  have mul : LineBundleClass.mk L * LineBundleClass.mk M = LineBundleClass.mk η := by
    rw [rep, mul_inv_cancel_left]
  have pos : 0 < Module.finrank K (Scheme.Modules.Cohomology M.obj 0) := by
    rw [← Trace.ranks L M r dual mul]
    unfold L
    rw [InvertibleSheaf.pullback_obj_obj, finrank_cohomology_pullback_eq_of_isPullback sq,
      Trace.ranks ω (InvertibleSheaf.trivial X) h can (by rw [mk_trivial, mul_one]),
      finrank_cohomology_zero_trivial_eq_one_of_surjective k h.constants.2]
    decide
  obtain ⟨D, eff, d⟩ := r.divisor_of_section M pos
  obtain ⟨P, p⟩ := r.line_surjective (LineBundleClass.mk L)
  have sum : r.line (D + P) = LineBundleClass.mk η := by
    rw [add_comm, r.line_add, p, d, mul]
  have compare (a : LineBundleClass X) :
      RegularSurface.chi K (pullback g a * r.line (D + P)) =
        RegularSurface.chi K (pullback g a * r.line P) := by
    rw [sum, p, show LineBundleClass.mk L = pullback g (LineBundleClass.mk ω) from
      (pullback_mk _ _).symm, ← pullback_mul,
      RegularSurface.chi_dual (r.serreRanks dual)
        (b := pullback g a⁻¹) (by rw [pullback_inv, mul_comm _ (LineBundleClass.mk η),
          mul_assoc, mul_inv_cancel, mul_one])]
    unfold RegularSurface.chi
    rw [eulerCharBelow_pullback sq, eulerCharBelow_pullback sq]
    exact RegularSurface.chi_dual (h.serreRanks can) (by rw [inv_mul_cancel_left])
  obtain ⟨A, amp⟩ := h.ample
  obtain ⟨H, he⟩ := r.line_surjective (pullback g A)
  have eq : r.pairing D H = 0 := by
    have twist := compare A
    have untwisted := compare 1
    rw [pullback_one, one_mul, one_mul] at untwisted
    rw [← he, ← r.line_add, ← r.line_add] at twist
    have e := r.chi_pairing r.cohomologyBounds H (D + P)
    rw [twist, untwisted, r.chi_pairing r.cohomologyBounds, map_add, LinearMap.add_apply] at e
    omega
  have z := r.effective_zero_of_ample eff (by rw [he]; exact LinearSystem.ample_inverse g amp) eq
  rw [← sum, z, zero_add, p, pullback_mk]

/-- A canonical bundle upstairs passes the same zero-degree tests. -/
theorem RegularSurface.canonical_zero_extension (can : IsCanonical k X ω)
    (dual : IsCanonical K (scalarExtension k X K) η) (zero : TestDegrees k X ω (· = 0)) :
    TestDegrees K (scalarExtension k X K) η (· = 0) := by
  rw [testDegrees_iff_intersection, h.canonical_class_extension r can dual, pullback_mk]
  exact (testDegrees_iff_intersection _ _ _).mp (h.scalar_zero K zero)

end Surfaces.Red
