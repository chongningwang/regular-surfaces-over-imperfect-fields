/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootDescent

/-! # Case C when the contractions end at a positive surface

The single exponent p holds on the original surface. The argument uses
no Albanese hypothesis at this endpoint.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {L : LineBundleClass X}
  {p : ℕ} [Fact p.Prime] [CharP k p]

namespace ResolvedChange

variable (m : ResolvedChange h p ω)

omit [Fact p.Prime] [CharP k p] in
theorem height :
    let _ := h.integral
    let _ := m.A.regular.integral
    Frobenius.HeightOne p (m.A.σ ≫ m.b.f).functionFieldMap.hom := by
  intro _ _ z
  obtain ⟨w, rfl⟩ := (Modification.bijective m.A.σ).2 z
  obtain ⟨r, hr⟩ := m.b.generic w
  exact ⟨r, by
    rw [Scheme.Hom.functionFieldMap_comp, CommRingCat.hom_comp, RingHom.comp_apply, hr, map_pow]⟩

theorem via_canonical {Z : Model m.b.F} (g : m.A.Y ⟶ Z.X) [IsModification g]
    (cmp : EffectiveDiscrepancy m.model Z g) {j : ℕ} (hj : 0 < j)
    (c : AlphaCover m.b.F p (j • (-Z.K))) {M : LineBundleClass Z.X}
    (eq : pullback m.A.σ (pullback m.b.f L) = pullback g M)
    (triv : pullback c.b.f M = 1) : L ^ p = 1 := by
  have := m.b.characteristic
  have := m.A.regular.integral
  have := h.integral
  have := h.regularScheme
  exact c.descend m.A.regular (m.A.σ ≫ m.b.f) m.height g
    (m.canonical_root g cmp hj c.cls) (by rw [← pullback_comp, eq]) triv

theorem positive_case (geom : SurfaceGeometryIn.{u} p)
    {Z : Model m.b.F} (run : m.model.Reaches Z) (pt : PositiveEnd Z)
    (num : NumTrivial k X L) : L ^ p = 1 := by
  have := m.b.characteristic
  obtain ⟨g, M, modif, -, n, eq, cmp⟩ := discrepancy_descent run (m.pull num)
  by_cases t : M = 1
  · exact m.descend (by rw [eq, t, pullback_one])
  obtain ⟨j, last⟩ := pt.last_canonical n t
  obtain ⟨c⟩ := last.cover (p := p)
  exact m.via_canonical g cmp last.positive c eq (pt.cover_trivial geom last c n)

end ResolvedChange

theorem caseC_or_ruling (test : RootNormality k p) (geom : SurfaceGeometryIn.{u} p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (line : NumTrivial k X L) :
    L ^ p = 1 ∨ ∃ m : ResolvedChange h p ω, Nonempty (NegativeRuling m.b.F m.A.Y m.K) := by
  obtain ⟨m⟩ := resolved_change test (fun F _ _ ↦ (geom F).toResolutionTheory) h can num nn
  have := m.b.characteristic
  rcases m.program (geom m.b.F).program (Fact.out : p.Prime).one_lt with ruled | ⟨Z, run, pt⟩
  · exact .inr ⟨m, ruled⟩
  exact .inl (m.positive_case geom run.reaches pt line)

end Surfaces.Eff
