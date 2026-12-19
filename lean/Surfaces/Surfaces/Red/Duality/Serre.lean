/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Factors
public import Surfaces.Red.Duality.Propagation

/-! # Serre vanishing in degree one for line bundles on regular projective surfaces -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.Serre

universe u

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
  (h : RegularSurface k X)

open RegularSurface Ample

include h

/-- A positive bundle with an affine nonvanishing locus gives eventual
vanishing for any starting line bundle. -/
theorem affine_vanishing (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (nv : Nonempty (L.obj.nonvanishingLocus s)) (aff : IsAffineOpen (L.obj.nonvanishingLocus s))
    (pos : ∀ t, let _ := curveOver k t
      0 < intersectionNumber k (prime t).subschemeι (mk L)) (b : LineBundleClass X) :
    ∀ᶠ n : ℕ in atTop, ∀ F : InvertibleSheaf X,
      mk F = b * mk L ^ n → Subsingleton (Cohomology F.obj 1) := by
  classical
  have := h.integral
  have := h.proper
  have := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have ne : s ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := nv
    rw [nonvanishingLocus_zero] at hx
    exact hx
  obtain ⟨N, bound⟩ := eventually_atTop.mp (good_section h pos L s ne b)
  let P (F : InvertibleSheaf X) := ∃ n : ℕ, N ≤ n ∧ mk F = b * mk L ^ n
  have closed : ∀ F, P F → ∀ j, P (product F (power L j)) := by
    rintro F ⟨n, hn, e⟩ j
    exact ⟨n + j, by omega, by rw [product_mk, power_mk, e, mul_assoc, pow_add]⟩
  have step : ∀ F, P F → P (product F L) ∧ Onto (Trace.multiply F L s) := by
    rintro F ⟨n, hn, e⟩
    refine ⟨⟨n + 1, by omega, by rw [product_mk, e, mul_assoc, pow_succ]⟩, ?_⟩
    rw [Trace.multiply]
    exact (onto_iso _).comp (bound n hn F e)
  let Q (r : ℕ) := ∃ F : InvertibleSheaf X, P F ∧ Module.finrank k (Cohomology F.obj 1) = r
  have ex : ∃ r, Q r := by
    obtain ⟨F, rep⟩ := mk_surjective (b * mk L ^ N)
    exact ⟨_, F, ⟨N, le_rfl, rep⟩, rfl⟩
  obtain ⟨F, hf, eq⟩ := Nat.find_spec ex
  have := vanish_min L s P step nv aff closed h F hf (fun G hg ↦ by
    rw [eq]
    exact Nat.find_min' ex ⟨G, hg, rfl⟩)
  obtain ⟨n, hn, e⟩ := hf
  filter_upwards [eventually_ge_atTop n] with m hm G rep
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  have : Subsingleton (Cohomology (product F (power L j)).obj 1) :=
    (onto_power L s P step F ⟨n, hn, e⟩ j).subsingleton
  obtain ⟨iso⟩ := mk_eq_mk_iff.mp (show mk G = mk (product F (power L j)) by
    rw [product_mk, power_mk, e, rep, pow_add, mul_assoc])
  exact (cohomologyBaseLinearEquivOfIso k iso 1).injective.subsingleton

/-- For every line bundle B and ample A, the groups H¹(X,B ⊗ Aⁿ)
vanish for all sufficiently large n, including every residue class. -/
theorem vanishing {a : LineBundleClass X} (amp : a.IsAmple) (b : LineBundleClass X) :
    ∀ᶠ n : ℕ in atTop, ∀ F : InvertibleSheaf X,
      mk F = b * a ^ n → Subsingleton (Cohomology F.obj 1) := by
  have := h.integral
  obtain ⟨d, hd, L, eq, s, hx, aff⟩ := amp.exists_isAffineOpen_nonvanishingLocus (genericPoint X)
  have pos (i : CodimensionOnePoint X) : let _ := curveOver k i
      0 < intersectionNumber k (prime i).subschemeι (mk L) := by
    let _ := curveOver k i
    have := h.prime_curve i
    have : RelativeDimensionLE 1 ((prime i).subscheme ↘ Spec (.of k)) :=
      (relativeDimensionLE_iff_of_field _).mpr (h.curveDim i).le
    have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
      k (X := (prime i).subscheme) (h.curveDim i).le
    dsimp only
    rw [eq, intersectionNumber_pow_of_isIntegral]
    exact mul_pos (by exact_mod_cast hd) (Ample.positive _ k amp)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_all.mpr fun r : Fin d ↦
    affine_vanishing h L s ⟨⟨_, hx⟩⟩ aff pos (b * a ^ r.val))
  filter_upwards [eventually_ge_atTop (d * N)] with n hn F rep
  have div : N ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
  apply hN _ div ⟨n % d, Nat.mod_lt n hd⟩ F
  rw [rep, eq, ← pow_mul, mul_assoc, ← pow_add, Nat.mod_add_div]

end Surfaces.Red.Serre

namespace Surfaces.Red.RegularSurface

universe u

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
  (h : RegularSurface k X)

theorem line_nsmul (H : SchemeWeilDivisor X) (n : ℕ) : h.line (n • H) = h.line H ^ n := by
  induction n with
  | zero => rw [zero_smul, h.line_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, h.line_add, ih, pow_succ]

/-- The vanishing needed to extend sections from a curve of the first kind. -/
theorem middle_vanishing (H : SchemeWeilDivisor X) (amp : (h.line H).IsAmple) :
    ∀ᶠ n : ℕ in atTop, h.middle (n • H) = 0 := by
  filter_upwards [Serre.vanishing h amp 1] with n van
  obtain ⟨F, rep⟩ := mk_surjective (h.line (n • H))
  have := van F (by rw [rep, one_mul, h.line_nsmul])
  rw [h.middle_eq F rep, Module.finrank_zero_of_subsingleton, Nat.cast_zero]

end Surfaces.Red.RegularSurface
