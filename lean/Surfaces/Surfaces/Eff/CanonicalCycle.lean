/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Adjunction
public import Surfaces.Eff.FiberProjection

/-! # The canonical relation on a resolved height-one change

Keep the full equality of line-bundle classes and the vanishing test
separate. The curve calculations work equally for the p-fold root change
and for a finite height-one witness.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {S Y : Scheme.{u}} [S.Over (Spec (.of k))]
  {h : RegularSurface k S} {μ : S ⟶ Y} {K C E : SchemeWeilDivisor S}
  {p : ℕ} {L : LineBundleClass S}

structure CanonicalCycle (h : RegularSurface k S) (μ : S ⟶ Y) (p : ℕ)
    (K C E : SchemeWeilDivisor S) (L : LineBundleClass S) : Prop where
  theory : h.SerreTheory K
  min : ∀ j : CodimensionOnePoint S, IsClosed {μ (j : S)} → 0 ≤ row h j K
  strict : StrictPart μ C
  nonzero : C ≠ 0
  exceptional : Exceptional.Supported μ E
  effective : ∀ j, 0 ≤ E j
  canonical : h.line (K + ((p - 1) • C + E)) = L
  num : NumTrivial k S L

namespace CanonicalCycle

variable (c : CanonicalCycle h μ p K C E L)

include c

theorem negative (hp : 1 < p) :
    ∃ H, (h.line H).IsAmple ∧ h.pairing K H < 0 := by
  obtain ⟨H, a, pos⟩ := ample_divisor h
  have eff (i) : 0 ≤ ((p - 1) • C + E) i := by
    rw [Finsupp.add_apply]
    exact add_nonneg (scaled_effective c.strict.effective _ i) (c.effective i)
  have ne := scaled_nonzero c.strict.effective c.nonzero c.effective (Nat.sub_pos_of_lt hp)
  have u := numTrivial_pair h (A := K + ((p - 1) • C + E)) (c.canonical.symm ▸ c.num) H
  rw [map_add, LinearMap.add_apply] at u
  exact ⟨H, a, by have := pair_pos h eff ne pos; omega⟩

theorem extract {i : CodimensionOnePoint S} {m : ℕ} (mult : C i = m) (pos : 0 < m)
    (gen : weight k i ≤ (curveGenus k i : ℤ)) :
    ∃ R : SchemeWeilDivisor S, C = m • primeDiv i + R ∧
      Balance h μ K ((p - 1) • R) E i ((p - 1 : ℕ) * (m : ℤ)) ∧
      h.line (K + (((p - 1 : ℕ) * (m : ℤ)) • primeDiv i + (p - 1) • R + E)) = L := by
  obtain ⟨R, eq, away, eff⟩ := split_prime mult c.strict.effective
  have rest := c.strict.residual eq eff
  have rep := c.canonical
  rw [eq, smul_add, smul_smul] at rep
  have rep' : h.line (K + (((p - 1 : ℕ) * (m : ℤ)) • primeDiv i +
      (p - 1) • R + E)) = L := by rw [← Nat.cast_mul, natCast_zsmul]; exact rep
  refine ⟨R, eq, ⟨c.theory, c.min, ⟨scaled_effective eff _, ?_⟩, ?_, c.exceptional, c.effective,
    ?_, gen, rep'.symm ▸ c.num⟩, rep'⟩
  · intro j hj
    rw [Finsupp.smul_apply, rest.away j hj, smul_zero]
  · rw [Finsupp.smul_apply, away, smul_zero]
  · by_contra ne
    have := c.strict.away i (c.exceptional i (Finsupp.mem_support_iff.mpr ne))
    omega

variable {B : Scheme.{u}} [B.Over (Spec (.of k))] [B.IsCurveOver k]
  {g : S ⟶ B}

theorem generic_relation (base : g ≫ B ↘ Spec (.of k) = S ↘ Spec (.of k))
    (amp : ∃ H : LineBundleClass B, H.IsAmple) (conic : fiberDegree g K = -2)
    (vertical : ∀ i : CodimensionOnePoint S, IsClosed {μ (i : S)} →
      ¬ IsDominant (onPrime g i)) : ((p - 1 : ℕ) : ℤ) * fiberDegree g C = 2 := by
  have z := fiberDegree_zero h base amp (D := K + ((p - 1) • C + E)) (c.canonical.symm ▸ c.num)
  have ze := fiberDegree_vertical g (D := E) (fun i hi ↦ vertical i (c.exceptional i hi))
  rw [map_add, conic, map_add, ze, add_zero, map_nsmul, nsmul_eq_mul] at z
  omega

end CanonicalCycle

end Surfaces.Eff
