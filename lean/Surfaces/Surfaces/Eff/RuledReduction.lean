/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.HorizontalSplit
public import Surfaces.Eff.RelativeProgram
public import Surfaces.Eff.RulingRank
public import Surfaces.Eff.LargePicard

/-! # The two remaining configurations on a ruling

If a numerical line has nontrivial p-th power, a horizontal fixed
bisection of negative square can occur only in characteristic two.
Otherwise one has a relatively minimal genus-one ruling with no
exceptional curves on the resolution.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {P : LineBundleClass X}
  {p : ℕ}

namespace ResolvedChange

variable (m : ResolvedChange h p ω) (r : NegativeRuling m.b.F m.A.Y m.K)

theorem flat_clear (f : FlatRuling m.model r) (i : CodimensionOnePoint m.A.Y) :
    ¬ IsClosed {m.A.σ (i : m.A.Y)} := by
  intro cl
  have := m.A.regular.integral
  have low := m.cycle.min i cl
  have high : 0 ≤ row m.A.regular i (-m.K) := f.nef i
  rw [map_neg] at high
  have z : row m.A.regular i m.K = 0 := by omega
  have sq := f.minimal.isotropic m.cycle.theory f.exception.2.1 z
  change row m.A.regular i (primeDiv i) = 0 at sq
  rw [row_prime] at sq
  exact (exceptional_neg m.A.regular (m.b.ample h) cl).ne sq

theorem flat_exceptional (f : FlatRuling m.model r) : m.E = 0 := by
  have := m.A.regular.integral
  exact Finsupp.ext fun i ↦ Finsupp.notMem_support_iff.mp fun hi ↦
    m.flat_clear r f i (m.cycle.exceptional i hi)

theorem delta_num : NumTrivial m.b.F m.A.Y (m.A.regular.line (m.K + m.delta)) := by
  have := m.A.regular.integral
  exact m.cycle.canonical.symm ▸ m.cycle.num

variable [Fact p.Prime] [CharP k p]

theorem ruled_reduction (geom : SurfaceGeometryIn.{u} p) (can : IsCanonical k X ω)
    (num : NumTrivial k X (LineBundleClass.mk ω)) (line : NumTrivial k X P)
    (bad : P ^ p ≠ 1) :
    (p = 2 ∧ ∃ i, FixedBisection m.model r m.delta i) ∨ FlatRuling m.model r := by
  have := m.A.regular.integral
  have := m.b.characteristic
  have sec (j) (pos : 0 < m.delta j) (one : horizontalDegree (onPrime r.g j) = 1) :=
    (m.section_nonnegative can num line bad r one pos).1
  rcases split_alternative (A := m.model) (r := r) (D := m.delta) m.cycle.full_effective
    (m.cycle.total_degree r) m.delta_num sec with ⟨H, V, -, b⟩ | ⟨i, fix⟩
  · exact .inr (((m.split_case geom b line).resolve_left bad).1)
  have p2 : p = 2 := by
    have pr := (Fact.out : p.Prime).two_le
    by_contra ne
    have n := mt (m.descend (L := P)) bad
    have one := m.cycle.odd_section r (by omega) (m.pull line) n
      (i := i) (show 0 < m.delta i by rw [fix.coeff]; decide) (by rw [fix.two]; decide)
    exact (show (1 : ℕ) ≠ 2 by decide) (one.symm.trans fix.two)
  exact .inl ⟨p2, i, fix⟩

theorem reduction (geom : SurfaceGeometryIn.{u} p) (can : IsCanonical k X ω)
    (num : NumTrivial k X (LineBundleClass.mk ω)) (line : NumTrivial k X P)
    (bad : P ^ p ≠ 1) :
    (p = 2 ∨ p = 3) ∧ ∃ r : NegativeRuling m.b.F m.A.Y m.K,
      (p = 2 ∧ ∃ i, FixedBisection m.model r m.delta i) ∨ FlatRuling m.model r := by
  have := m.b.characteristic
  have low : p < 5 := lt_of_not_ge fun large ↦ bad (m.b.descend h (m.large_pull large geom line))
  have hp := Fact.out (p := p.Prime)
  have small : p = 2 ∨ p = 3 := by
    have := hp.two_le
    have ne : p ≠ 4 := fun e ↦ (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    omega
  rcases m.program (geom m.b.F).program hp.one_lt with ruled | ⟨Z, run, pt⟩
  · obtain ⟨t⟩ := ruled
    exact ⟨small, t, m.ruled_reduction t geom can num line bad⟩
  exact (bad (m.positive_case geom run.reaches pt line)).elim

end ResolvedChange

end Surfaces.Eff
