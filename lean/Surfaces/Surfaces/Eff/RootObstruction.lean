/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootDerivative

/-! # The canonical root equation descends on function fields

A derivative outside the field of constants would give a numerically
trivial divisor, effective off the exceptional locus and strictly positive
on a boundary component. Negativity extends effectivity to the whole
surface, giving a contradiction.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification

variable {k : Type u} [Field k] {S Y : Scheme.{u}} [S.Over (Spec (.of k))]
  {h : RegularSurface k S} {μ : S ⟶ Y} [IsModification μ] [IsNoetherian Y]
  {K C E H Q P : SchemeWeilDivisor S} {p m : ℕ} {L : LineBundleClass S}

theorem CanonicalCycle.obstruction (c : CanonicalCycle h μ p K C E L)
    (amp : ∃ a : LineBundleClass Y, a.IsAmple) (hp : 1 < p) (hm : 0 < m)
    (eff : ∀ i, 0 ≤ Q i) (line : h.line H = h.line (m • (-K + Q))) (pr : h.line P = 1)
    (pole : ∀ i : CodimensionOnePoint S, ¬ IsClosed {μ (i : S)} →
      (p : ℤ) * H i ≤ P i + C i) : False := by
  let Δ := (p - 1) • C + E
  let R := P - p • H + (p * m) • (Δ + Q)
  have can : h.pairing (-K) = h.pairing Δ := by
    have z : h.pairing (K + Δ) = 0 :=
      (pairing_zero_iff h).mpr (c.canonical.symm ▸ c.num)
    rw [map_add, add_eq_zero_iff_eq_neg] at z
    rw [map_neg, z, neg_neg]
  have rep : h.pairing H = m • h.pairing (Δ + Q) := by
    rw [show h.pairing H = h.pairing (m • (-K + Q)) from LinearMap.ext (h.pairing_congr line),
      map_nsmul, map_add, can, map_add _ Δ Q]
  have num : NumTrivial k S (h.line R) := by
    have z : h.pairing P = 0 := (pairing_zero_iff h).mpr (pr.symm ▸ numTrivial_one)
    rw [← pairing_zero_iff, show R = _ from rfl, map_add, map_sub, z, map_nsmul, rep,
      map_nsmul, mul_smul, zero_sub, neg_add_cancel]
  have outside (i : CodimensionOnePoint S) (nc : ¬ IsClosed {μ (i : S)}) : C i ≤ R i := by
    have pc := c.strict.effective i
    have two : 2 * C i ≤ (↑(p * m) : ℤ) * (Δ + Q) i := by
      apply mul_le_mul _ _ pc (by positivity)
      · have lo := Nat.mul_le_mul hp hm
        omega
      change C i ≤ (↑(p - 1) : ℤ) * C i + E i + Q i
      have ge := le_mul_of_one_le_left pc (show (1 : ℤ) ≤ ↑(p - 1) by omega)
      have := c.effective i
      have := eff i
      omega
    have bound := pole i nc
    change C i ≤ P i - p * H i + (↑(p * m) : ℤ) * (Δ + Q) i
    omega
  have pos := effective_of_exceptional_rows h amp (μ := μ) (D := R)
    (fun i nc ↦ (c.strict.effective i).trans (outside i nc))
    (fun i _ ↦ ((numTrivial_rows h).mp num i).le)
  have zero := effective_zero h pos num
  apply c.nonzero
  apply Finsupp.ext
  intro i
  rw [Finsupp.zero_apply]
  by_cases cl : IsClosed {μ (i : S)}
  · exact c.strict.away i cl
  exact le_antisymm ((outside i cl).trans_eq (DFunLike.congr_fun zero i)) (c.strict.effective i)

end Surfaces.Eff
