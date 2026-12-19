/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.OddRuling
public import Surfaces.Eff.PrimeDegree
public import Surfaces.Eff.PrimeTransform

/-! # Nonnegative self-intersection of a horizontal section

The nontrivial line on the base forces a genus lower bound both
on the section and on its image downstairs. Comparing the total
transform with the exceptional correction then applies to every
positive multiplicity.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {S Y : Scheme.{u}} [S.Over (Spec (.of k))]
  {h : RegularSurface k S} {μ : S ⟶ Y} {K C E R : SchemeWeilDivisor S}
  {p : ℕ} {L P : LineBundleClass S} {i : CodimensionOnePoint S}

theorem Balance.nonnegative [IsModification μ] [IsNoetherian Y]
    {b : ℤ} (s : Balance h μ K R E i b)
    (amp : ∃ a : LineBundleClass Y, a.IsAmple) (A : TotalTransform h μ i)
    (pos : 0 < b) : 0 ≤ h.entry i i ∧ row h i A.V = 0 := by
  have lo := away_nonneg h (s.compare amp A) (i := i) (by simp [s.away, A.away])
  have high := A.nonnegative
  simp only [map_sub, map_add, map_zsmul, smul_eq_mul, row_prime] at high lo
  have v := away_nonneg h A.effective A.away
  have adj := s.adjunction
  have a := mul_nonneg (by omega : 0 ≤ b - 1) high
  have d := mul_nonneg A.positive.le (away_nonneg h s.residual.effective s.rest)
  have g := mul_nonneg A.positive.le (sub_nonneg.mpr s.genus)
  have z : row h i A.V = 0 := by
    apply le_antisymm _ v
    linear_combination A.α * adj + lo + a + d + 2 * g
  rw [z, add_zero] at high
  exact ⟨nonneg_of_mul_nonneg_right high A.positive, z⟩

theorem CanonicalCycle.section_square [IsModification μ] [IsNoetherian Y]
    (c : CanonicalCycle h μ p K C E L) (amp : ∃ a : LineBundleClass Y, a.IsAmple)
    (nc : ¬ IsClosed {μ (i : S)}) (gen : weight k i ≤ (curveGenus k i : ℤ))
    (A : TotalTransform h μ i) (pos : 0 < ((p - 1) • C + E) i) :
    0 ≤ h.entry i i ∧ Clear h μ i := by
  have z : E i = 0 := Finsupp.notMem_support_iff.mp fun hi ↦ nc (c.exceptional i hi)
  rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, z, add_zero] at pos
  have cp : 0 < C i := pos_of_mul_pos_right pos (Int.natCast_nonneg _)
  have eq := (Int.toNat_of_nonneg cp.le).symm
  obtain ⟨_, -, s, -⟩ := c.extract eq (by omega) gen
  obtain ⟨self, away⟩ := s.nonnegative amp A (by rwa [← eq])
  exact ⟨self, clear_of_zero A nc away⟩

variable {F : Type u} [Field F] {X : Scheme.{u}} [X.Over (Spec (.of F))]
  (a : RegularSurface F X) {ω : InvertibleSheaf X} {M : LineBundleClass X}

include a in
theorem NegativeRuling.image_genus (r : NegativeRuling k S K) (th : h.SerreTheory K)
    (q : S ⟶ X) {j : CodimensionOnePoint X} (ij : q i = j)
    (one : horizontalDegree (onPrime r.g i) = 1) (num : NumTrivial F X M)
    (pull : NumTrivial k S (pullback q M)) (ne : pullback q M ≠ 1) :
    weight F j ≤ (curveGenus F j : ℤ) := by
  by_contra! low
  obtain ⟨g, fac, -⟩ := prime_factor q ij
  have dom := horizontal_dominant (one.symm ▸ Nat.one_pos : 0 < horizontalDegree (onPrime r.g i))
  have eq := section_norm h r.base (r.descent th pull) dom (n := 1) (by
    rw [pow_one, pullback_comp, show (prime i).subschemeι ≫ q = _ from fac,
      ← pullback_comp, restrict_one a num low, pullback_one])
  rw [one, one_mul, pow_one] at eq
  exact ne eq

variable {a} (m : ResolvedChange a p ω)

/-- The full effective anticanonical divisor on the resolution. -/
noncomputable abbrev ResolvedChange.delta : SchemeWeilDivisor m.A.Y :=
  let _ := m.A.regular.integral
  (p - 1) • Modification.strict m.A.σ m.D + m.E

include m in
theorem ResolvedChange.section_nonnegative (can : IsCanonical F X ω)
    (num : NumTrivial F X (LineBundleClass.mk ω)) (line : NumTrivial F X M) (bad : M ^ p ≠ 1)
    (r : NegativeRuling m.b.F m.A.Y m.K) {i : CodimensionOnePoint m.A.Y}
    (one : horizontalDegree (onPrime r.g i) = 1)
    (pos : 0 < m.delta i) :
    0 ≤ m.A.regular.entry i i ∧ Clear m.A.regular m.A.σ i := by
  have := m.A.regular.integral
  have := a.integral
  have n := m.pull line
  have ne := mt (m.descend (L := M)) bad
  have nc := r.nonexceptional_section m.cycle.theory n ne one
  have homeo := IsUniversalHomeomorphism.isHomeomorph m.b.f
  obtain ⟨j, eq⟩ := prime_downstairs m.A.regular (m.b.Y ↘ Spec (.of m.b.F)) m.A.σ homeo nc
  have low := r.section_lower m.cycle.theory n ne one
  rw [pullback_comp] at n ne
  have gen := r.image_genus a m.cycle.theory _ eq one line n ne
  obtain ⟨T⟩ := total_transform a m.A.regular (m.b.Y ↘ Spec (.of m.b.F)) m.A.σ homeo m.b.v
    m.square nc eq (nonnegative_square a can num gen)
  exact m.cycle.section_square (m.b.ample a) nc low T pos

end Surfaces.Eff
