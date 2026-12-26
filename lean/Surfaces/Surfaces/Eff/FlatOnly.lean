/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NoFixedBisection
public import Surfaces.Eff.RulingAbel

/-! # Reduction to the relatively minimal genus-one ruling

Combine the pole relation, adjunction and the double-cover estimate.
No separable closedness is required.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {L : LineBundleClass X}
  {p : ℕ} [Fact p.Prime] [CharP k p]

theorem ResolvedChange.flat_only (m : ResolvedChange h p ω) (roots : FullRoots m.b)
    (geom : SurfaceGeometryIn.{u} p) (can : IsCanonical k X ω)
    (num : NumTrivial k X (LineBundleClass.mk ω)) (line : NumTrivial k X L) (bad : L ^ p ≠ 1)
    (abel : p = 2 → HigherGenusAbel m.b.F)
    (tr : TrivialAlbanese m.b.F m.A.Y) :
    let _ := m.A.regular.integral
    let _ := m.A.regular.proper
    let _ := isNoetherian_of_finiteType (m.A.Y ↘ Spec (.of m.b.F))
    ∃ r : NegativeRuling m.b.F m.A.Y m.K, FlatRuling m.model r ∧
      ∃ j : CodimensionOnePoint r.B, Nonempty (PoleData m.b.F r.g m.A.σ m.delta (j : r.B)) := by
  intro _ _ _
  have := m.b.characteristic
  obtain ⟨-, r, alt⟩ := m.reduction geom can num line bad
  have nt := mt (m.descend (L := L)) bad
  have n := m.pull line
  have pole : ∃ b : r.B, Nonempty (PoleRelation m.b.F p b) := by
    rcases alt with ⟨two, -⟩ | flat
    · exact r.pole m.A.regular m.cycle.theory (HigherGenusAbel.curveAbel (abel two)) tr n nt
    exact pole_relation (r.base_constants m.A.regular)
      (r.nonsmooth_genus_one m.A.regular tr flat.exception.1)
  obtain ⟨b, ⟨rel⟩⟩ := pole
  obtain ⟨w⟩ := m.pole_data roots r rel
  rcases alt with ⟨rfl, i, fix⟩ | flat
  · refine (fix.impossible (m.b.ample h) m.cycle.min
      (r.positive_genus m.cycle.theory n nt) rel w ?_).elim
    intro a ne
    obtain ⟨d, nz, bound⟩ := m.detect roots ne
    exact ⟨d, nz, bound, m.cycle.constant_derivative (m.b.ample h) bound a⟩
  exact ⟨r, flat, ⟨b, closed_codim m.b.F rel.closed⟩, ⟨w⟩⟩

end Surfaces.Eff
