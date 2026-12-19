/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SplitBoundary
public import Surfaces.Eff.RuledTwist
import all Surfaces.Red.Models.Contractions.Run

/-! # Vertical contractions and the exceptional case of genus one

Termination uses the numerical rank bound. The obstruction to a
last blowdown puts the entire exceptional case on the original
resolution, including relative minimality there.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A : Model k} {H V : SchemeWeilDivisor A.X}
  {r : NegativeRuling k A.X A.K}

/-- Data at a relatively minimal endpoint with canonical square zero. -/
structure FlatRuling (A : Model k) (r : NegativeRuling k A.X A.K) : Prop where
  minimal : RelMinimal A.regular r
  nef : A.AntiNef
  exception : GenusOneException A r

theorem SplitBoundary.reduce (b : SplitBoundary A r H V) (th : SurfaceTheory k)
    (can : CanonicalModel A) :
    (∃ Z, A.Reaches Z ∧ CanonicalModel Z ∧ Z.AntiNef ∧
      ∃ t : NegativeRuling k Z.X Z.K, ¬ GenusOneException Z t) ∨
    FlatRuling A r ∧ V = 0 ∧ A.regular.pairing H H = 0 := by
  obtain ⟨n, bound⟩ : ∃ n, ¬ A.Family n := ⟨_, A.rank_bound (th.finite _)⟩
  induction n generalizing A with
  | zero => exact (bound ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩).elim
  | succ n ih =>
    by_cases min : RelMinimal A.regular r
    · by_cases exc : GenusOneException A r
      · exact .inr ⟨⟨min, b.anti min, exc⟩, b.flat min exc.2.1⟩
      exact .inl ⟨A, .refl, can, b.anti min, r, exc⟩
    unfold RelMinimal at min
    push Not at min
    obtain ⟨i, cl, neg, self⟩ := min
    obtain ⟨B, s, canB, -, fibers, eq⟩ := contraction_step_at th.dual th.restrict can self neg
    obtain ⟨t, deg⟩ := ruling_down s r fibers (eq.symm ▸ cl)
    rcases ih (b.push s deg) canB (fun v ↦ bound (s.raise v)) with
      ⟨Z, run, rest⟩ | ⟨-, z, sq⟩
    · exact .inl ⟨Z, Relation.ReflTransGen.head ⟨s⟩ run, rest⟩
    exact (b.obstruction s z sq).elim

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] {h : RegularSurface k X}
  {ω : InvertibleSheaf X} {P : LineBundleClass X} {p : ℕ} [Fact p.Prime] [CharP k p]

theorem ResolvedChange.split_case (m : ResolvedChange h p ω)
    (geom : SurfaceGeometryIn.{u} p) {r : NegativeRuling m.b.F m.A.Y m.K}
    {H V : SchemeWeilDivisor m.A.Y} (b : SplitBoundary m.model r H V)
    (num : NumTrivial k X P) :
    P ^ p = 1 ∨ FlatRuling m.model r ∧ V = 0 ∧ m.A.regular.pairing H H = 0 := by
  have := m.b.characteristic
  rcases b.reduce (geom m.b.F).program ⟨m.Ω, m.canonical, m.rep⟩ with
    ⟨Z, run, can, nef, t, e⟩ | rest
  · exact .inl ((m.ruled_case geom run t can nef num).resolve_right e)
  exact .inr rest

end Surfaces.Eff
