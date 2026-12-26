/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartParameters
public import Surfaces.Eff.ChartStep

/-! # Finite local principalization trees for coordinate ideals -/

public section

open IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

universe u

section
variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- On this chart the transformed ideal is principal outside finitely many
closed points of the exceptional fibre. Continue at those local rings. -/
@[expose] def Branch (P : ∀ (A : Type u) [CommRing A] [IsLocalRing A], Ideal A → Prop)
    (I : Ideal R) (x : R) : Prop :=
  ∃ T : Set (PrimeSpectrum (Chart x)), T.Finite ∧ (∀ p ∈ T, IsClosed {p}) ∧
    (∀ p ∈ T, algebraMap R (Chart x) x ∈ p.asIdeal) ∧
    ∀ p : PrimeSpectrum (Chart x),
      let A := Localization.AtPrime p.asIdeal
      let L := (I.map (algebraMap R (Chart x))).map (algebraMap (Chart x) A)
      (p ∈ T → P A L) ∧ (p ∉ T → L.IsPrincipal)

/-- The two charts of each point blowup are treated simultaneously.
The depth counts successive blowups along a branch. -/
@[expose] def PrincipalTree : ℕ → ∀ (R : Type u) [CommRing R] [IsLocalRing R], Ideal R → Prop
  | 0, _, _, _, I => I.IsPrincipal
  | n + 1, A, _, _, I => I.IsPrincipal ∨
    ∃ x y : A, maximalIdeal A = Ideal.span {x, y} ∧
      Branch (PrincipalTree n) I x ∧ Branch (PrincipalTree n) I y

theorem Bound.tree [IsNoetherianRing R] {n : ℕ} {I : Ideal R} (h : Bound I n)
    (params : ∃ x y : R, maximalIdeal R = Ideal.span {x, y}) : PrincipalTree n R I := by
  induction n generalizing R with
  | zero => exact h.zero
  | succ n ih =>
    rw [PrincipalTree]
    by_cases bad : I.IsPrincipal
    · exact Or.inl bad
    have nz : I ≠ ⊥ := by
      rintro rfl
      exact bad inferInstance
    have branch (x y : R) (gen : maximalIdeal R = Ideal.span {x, y}) :
        Branch (PrincipalTree n) I x := by
      obtain ⟨T, finite, closed, mem, residuals⟩ := h.chart nz bad gen
      have := chart_noetherian gen
      refine ⟨T, finite, closed, mem, fun p ↦ ⟨fun hp ↦ ?_, (residuals p).2⟩⟩
      exact ih (residuals p).1 (chart_parameters gen p (mem p hp))
    obtain ⟨x, y, gen⟩ := params
    exact Or.inr ⟨x, y, gen, branch x y gen, branch y x (by rw [Set.pair_comm]; exact gen)⟩

end

variable {R : Type u} [CommRing R]

/-- Every ideal of a two-dimensional regular local ring admits a finite
tree of quadratic transforms with principal leaves. -/
theorem principal_tree [IsRegularLocalRing R] (dim : ringKrullDim R = 2) (I : Ideal R) :
    ∃ n, PrincipalTree n R I := by
  by_cases nz : I = ⊥
  · subst I
    exact ⟨0, by rw [PrincipalTree]; infer_instance⟩
  obtain ⟨n, hn⟩ := bounded dim.le I nz
  obtain ⟨x, y, e⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal dim
  exact ⟨n, hn.tree ⟨x, y, e.symm⟩⟩

/-- At a principal leaf one of the original coordinates generates the
coordinate ideal. Dividing by it gives a tuple in the corresponding
standard projective chart. -/
theorem normalized_coordinates [IsLocalRing R] {ι : Type*} (v : ι → R)
    (nz : ∃ i, v i ≠ 0) (principal : (Ideal.span (Set.range v)).IsPrincipal) :
    ∃ i : ι, v i ≠ 0 ∧ ∃ w : ι → R, w i = 1 ∧ ∀ j, v j = v i * w j := by
  classical
  let I := Ideal.span (Set.range v)
  have ne : I ≠ ⊥ := by
    obtain ⟨i, hi⟩ := nz
    intro e
    have h : v i ∈ I := Ideal.subset_span (Set.mem_range_self i)
    rw [e] at h
    exact hi h
  obtain ⟨a, ha⟩ := principal.principal
  change I = Ideal.span {a} at ha
  have dvd (j) : a ∣ v j := Ideal.mem_span_singleton.mp
    (ha ▸ (show v j ∈ I from Ideal.subset_span (Set.mem_range_self j)))
  choose b hb using dvd
  have ex : ∃ i, IsUnit (b i) := by
    by_contra! non
    apply ne
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) I
      (by rw [ha]; exact Submodule.fg_span_singleton _)
    · apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      rw [hb, mul_comm]
      exact Ideal.mul_mem_mul (mem_nonunits_iff.mpr (non j) : b j ∈ maximalIdeal R)
        (ha.symm ▸ Ideal.subset_span (Set.mem_singleton a) : a ∈ I)
    rw [ringJacobson_eq_maximalIdeal]
  obtain ⟨i, hi⟩ := ex
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hi
  have eq (j) : v j = v i * (c * b j) := by
    rw [hb j, hb i, mul_assoc, ← mul_assoc (b i), hc, one_mul]
  refine ⟨i, ?_, fun j ↦ if j = i then 1 else c * b j, ite_eq_left rfl, fun j ↦ ?_⟩
  · obtain ⟨j, hj⟩ := nz
    intro e
    exact hj ((eq j).trans (by rw [e, zero_mul]))
  · by_cases h : j = i
    · simp [h]
    simpa [h] using eq j

end Surfaces.Eff.QuadraticTransform
