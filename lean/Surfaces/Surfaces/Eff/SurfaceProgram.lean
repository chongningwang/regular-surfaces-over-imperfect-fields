/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SteinRuling
import all Surfaces.Red.Models.Contractions.Run

/-! # The negative surface program

Finite generation bounds the number of point blowdowns. At each
stage the numerical alternative either gives a rank-one endpoint,
a square-zero curve defining a ruling, or an exceptional curve of
the first kind. Rulings lift to the starting surface.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A B : Model k}

/-- A sequence of point contractions, keeping the description of the
fibers needed to descend morphisms. -/
inductive Blowdowns : Model k → Model k → Prop
  | refl (A : Model k) : Blowdowns A A
  | head {A B C : Model k} (s : Model.Step A B) (fibers : ExceptionalFibers s)
      (rest : Blowdowns B C) : Blowdowns A C

theorem Blowdowns.reaches (run : Blowdowns A B) : A.Reaches B := by
  induction run with
  | refl => exact .refl
  | head s _ _ ih => exact Relation.ReflTransGen.head ⟨s⟩ ih

/-- Classical inputs for running the program over the chosen field. -/
structure SurfaceTheory (k : Type u) [Field k] : Prop where
  dual : CanonicalExists k
  restrict : CanonicalRestriction k
  stein : SteinCurve k
  finite : ∀ {X : Scheme.{u}} [X.Over (Spec (.of k))] (h : RegularSurface k X),
    Module.Finite ℤ h.pairing.range

/-- A useful endpoint for the non-ruled case of the program. -/
@[expose] def PositiveEnd (B : Model k) : Prop :=
  CanonicalModel B ∧ PositivePrimes B.regular ∧ ∃ H, NegativeTest B.regular B.K H

theorem PositiveEnd.anti (endpt : PositiveEnd B) (i) : 0 < row B.regular i (-B.K) := by
  obtain ⟨-, all, H, t⟩ := endpt
  exact t.positive_anti B.serre all i

theorem PositiveEnd.rank (endpt : PositiveEnd B) (D E F) :
    B.regular.pairing D D * B.regular.pairing E F =
      B.regular.pairing D E * B.regular.pairing D F := by
  obtain ⟨-, all, H, t⟩ := endpt
  exact t.rank_one B.serre all D E F

theorem program_of_bound (th : SurfaceTheory k) (n : ℕ) (bound : ¬ A.Family n)
    (can : CanonicalModel A) {H} (t : NegativeTest A.regular A.K H) :
    Nonempty (NegativeRuling k A.X A.K) ∨ ∃ Z, Blowdowns A Z ∧ PositiveEnd Z := by
  induction n generalizing A with
  | zero => exact (bound ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩).elim
  | succ n ih =>
    rcases t.alternative A.serre with all | ⟨i, le, neg⟩
    · exact .inr ⟨A, .refl _, can, all, H, t⟩
    rcases le.lt_or_eq with self | zero
    · obtain ⟨B, s, canB, gen, fibers⟩ := contraction_step th.dual th.restrict can self neg
      rcases ih (fun v ↦ bound (s.raise v)) canB (push_test s t) with ruled | ⟨Z, run, pt⟩
      · obtain ⟨r⟩ := ruled
        exact .inl (ruling_lift s r gen)
      exact .inr ⟨Z, .head s fibers run, pt⟩
    exact .inl (square_zero_ruling th.stein t A.serre zero neg)

theorem surface_program (th : SurfaceTheory k) (can : CanonicalModel A)
    {H} (t : NegativeTest A.regular A.K H) :
    Nonempty (NegativeRuling k A.X A.K) ∨ ∃ Z, Blowdowns A Z ∧ PositiveEnd Z :=
  program_of_bound th _ (A.rank_bound (th.finite _)) can t

variable {X Y : Scheme.{u}} [X.Over (Spec (.of k))] {h : RegularSurface k X}
  {p : ℕ} {ω : InvertibleSheaf X} {K C E : SchemeWeilDivisor X}
  {μ : X ⟶ Y} {L : LineBundleClass X}

theorem CanonicalCycle.test (c : CanonicalCycle h μ p K C E L) (hp : 1 < p) :
    ∃ H, NegativeTest h K H := by
  obtain ⟨H, eff, -, pos⟩ := h.positive_section
  have ne := scaled_nonzero c.strict.effective c.nonzero c.effective (Nat.sub_pos_of_lt hp)
  have z := numTrivial_pair h (A := K + ((p - 1) • C + E)) (c.canonical.symm ▸ c.num) H
  rw [map_add, LinearMap.add_apply] at z
  exact ⟨H, eff, pos, by have := pair_pos h c.full_effective ne pos; omega⟩

theorem ResolvedChange.program (m : ResolvedChange h p ω) (th : SurfaceTheory m.b.F)
    (hp : 1 < p) : Nonempty (NegativeRuling m.b.F m.A.Y m.K) ∨
      ∃ Z, Blowdowns m.model Z ∧ PositiveEnd Z := by
  have := m.A.regular.integral
  obtain ⟨H, t⟩ := m.cycle.test hp
  exact surface_program th (A := m.model) ⟨m.Ω, m.canonical, m.rep⟩ t

end Surfaces.Eff
