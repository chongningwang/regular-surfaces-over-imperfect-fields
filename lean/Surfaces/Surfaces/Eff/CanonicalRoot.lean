/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RunDiscrepancy

/-! # Height of a canonical root equation
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {p : ℕ} [Fact p.Prime] [CharP k p]

namespace ResolvedChange

variable (m : ResolvedChange h p ω)

/-- On the resolved field change a regular root equation with the indicated
twist has right hand side in the original function field. -/
theorem root_equation {j : ℕ} (hj : 0 < j) {B Q : SchemeWeilDivisor m.A.Y}
    (eff : ∀ i, 0 ≤ Q i) (line : m.A.regular.line B = m.A.regular.line (j • (-m.K + Q))) :
    let _ := h.integral
    let _ := m.A.regular.integral
    let _ := m.A.regular.proper
    let _ := isNoetherian_of_finiteType (m.A.Y ↘ Spec (.of m.b.F))
    ∀ z : m.A.Y.functionField, RootPresentation p B z →
      ∃ a : X.functionField, (m.A.σ ≫ m.b.f).functionFieldMap.hom a = z := by
  intro _ _ _ _ z pres
  have hp := (Fact.out : p.Prime).one_lt
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := m.A.regular.regularScheme
  have := m.b.proper
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  let _ := m.b.f.functionFieldMap.hom.toAlgebra
  have := expChar_of_injective_algebraMap
    (algebraMap X.functionField m.b.Y.functionField).injective p
  obtain ⟨n, x, det⟩ := m.formula.determinant
  obtain ⟨w, rfl⟩ := (Modification.bijective m.A.σ).2 z
  by_cases mem : w ∈ Set.range (algebraMap X.functionField m.b.Y.functionField)
  · obtain ⟨a, rfl⟩ := mem
    refine ⟨a, ?_⟩
    rw [Scheme.Hom.functionFieldMap_comp]
    rfl
  obtain ⟨P, pr, pole⟩ := det.on_resolution m.A.σ hp m.b.generic
    (Canonical.local_bases m.b.f hp m.b.height det.dimension) m.A.regular
    (m.b.Y ↘ Spec (.of m.b.F)) pres mem
  exact (m.cycle.obstruction (m.b.ample h) hp hj eff line pr pole).elim

theorem canonical_root {Z : Model m.b.F} (g : m.A.Y ⟶ Z.X) [IsModification g]
    (comp : EffectiveDiscrepancy m.model Z g) {j : ℕ} (hj : 0 < j)
    {a : Z.X.functionField} (cls : AlphaClass p (j • (-Z.K)) a) :
    let _ := h.integral
    let _ := m.A.regular.integral
    ∃ r : X.functionField,
      (m.A.σ ≫ m.b.f).functionFieldMap.hom r = g.functionFieldMap.hom a := by
  intro _ _
  obtain ⟨Q, eff, lift⟩ := comp.negative j
  obtain ⟨B, rep, pres⟩ := cls.transform Z.regular m.A.regular g
  exact m.root_equation hj eff (rep.trans lift) _ pres

end ResolvedChange

end Surfaces.Eff
