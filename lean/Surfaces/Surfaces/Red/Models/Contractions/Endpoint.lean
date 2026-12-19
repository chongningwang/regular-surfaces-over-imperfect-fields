/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.Run
public import Surfaces.Red.Mori
public import Surfaces.Red.Obstruction

/-! # Intersection calculations at the two Mori endpoints -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface

universe u

variable {k : Type u} [Field k] {X C : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {p : ℕ}

/-- A divisor supported on fibers pairs trivially with every line bundle from the base. -/
theorem vertical_pairing (g : X ⟶ C) (V : SchemeWeilDivisor X)
    (vertical : ∀ i ∈ V.support, Contracted g i)
    {L : LineBundleClass C} {D : SchemeWeilDivisor X}
    (rep : h.line D = LineBundleClass.pullback g L) : h.pairing V D = 0 := by
  have eq : V = ∑ i ∈ V.support, V i • Finsupp.single i (1 : ℤ) := by
    simp only [Finsupp.smul_single, Int.zsmul_eq_mul, mul_one]
    exact (Finsupp.sum_single V).symm
  rw [eq, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have zero := (vertical i hi).zero rep
  unfold row at zero
  rw [map_smul, LinearMap.smul_apply, zero, smul_zero]

/-- Data of a smooth ruling with a section S and the base twist of K + 2S. -/
structure SectionRuling (A : Model k) (p : ℕ) where
  S : CodimensionOnePoint A.X
  g : A.X ⟶ (prime S).subscheme
  section_eq : (prime S).subschemeι ≫ g = 𝟙 _
  smooth : Smooth g
  over : g ≫ (prime S).subschemeι ≫ (A.X ↘ Spec (.of k)) = A.X ↘ Spec (.of k)
  V : SchemeWeilDivisor A.X
  vertical : ∀ i ∈ V.support, Contracted g i
  L : LineBundleClass (prime S).subscheme
  twist : A.regular.line (A.K + (2 : ℕ) • Finsupp.single S 1) = LineBundleClass.pullback g L
  rep : A.regular.line V = LineBundleClass.pullback g L
  formula : CurveFormula p ((prime S).subschemeι ≫ (A.X ↘ Spec (.of k)))
    (2 * (curveGenus k S : ℤ) - 2 * weight k S)

namespace SectionRuling

variable {A : Model k} (R : SectionRuling A p)

/-- The square is independent of the self-intersection of the chosen section. -/
theorem square : A.square = -4 * (2 * (curveGenus k R.S : ℤ) - 2 * weight k R.S) := by
  let D := A.K + (2 : ℕ) • Finsupp.single R.S 1
  have zero : A.regular.pairing D D = 0 := by
    rw [A.regular.pairing_congr (R.twist.trans R.rep.symm)]
    exact vertical_pairing R.g R.V R.vertical R.twist
  have adj := A.serre.adjunction R.S
  unfold row at adj
  simp only [D, two_smul, map_add, LinearMap.add_apply, pairing_single, one_mul,
    A.regular.pairing_comm A.K (Finsupp.single R.S 1)] at zero
  unfold Model.square
  linarith

include R in
theorem reduced (hp : 5 ≤ p) (nonneg : 0 ≤ A.square) :
    GeometricallyReduced (A.X ↘ Spec (.of k)) := by
  rw [R.square] at nonneg
  have := R.formula.reduced hp (by omega)
  have := R.smooth
  rw [← R.over]
  exact reduced_smooth _ _

end SectionRuling

/-- The numerical classes are proportional to A. -/
def RankOne (h : RegularSurface k X) (A : SchemeWeilDivisor X) : Prop :=
  ∀ D E, h.pairing A A * h.pairing D E = h.pairing A D * h.pairing A E

/-- On a rank-one model the effective remainder and nonzero moving part suffice. -/
theorem point_excluded (hp : 7 ≤ p) (A M F : SchemeWeilDivisor X)
    (rank : RankOne h A) (upper : h.pairing A A ≤ 9)
    (pos : ∀ D, (∀ i, 0 ≤ D i) → D ≠ 0 → 0 < h.pairing A D)
    (mov : ∀ i, 0 ≤ M i) (ne : M ≠ 0) (eff : ∀ i, 0 ≤ F i)
    (eq : h.pairing A = h.pairing ((p - 1) • M + F)) : False := by
  have m := pos M mov ne
  have f : 0 ≤ h.pairing A F := by
    by_cases z : F = 0
    · simp [z]
    exact (pos F eff z).le
  have rem (D) : h.pairing D (A - (p - 1) • M) = h.pairing D F := by
    rw [map_sub, h.pairing_comm D A, eq, map_add, LinearMap.add_apply,
      h.pairing_comm _ D, h.pairing_comm F D, add_sub_cancel_left]
  have a : 0 < h.pairing A A := by
    have eq' := rem A
    rw [map_sub, map_nsmul, nsmul_eq_mul] at eq'
    have := mul_pos (show (0 : ℤ) < ↑(p - 1) by omega) m
    omega
  apply delPezzo_obstruction (h := h) hp A M _ upper
  · rw [rem]
    exact f
  · rw [rem, ← mul_nonneg_iff_of_pos_left a, rank]
    exact mul_nonneg m.le f
  rw [← mul_pos_iff_of_pos_left a, rank]
  exact mul_pos m m

end Surfaces.Red
