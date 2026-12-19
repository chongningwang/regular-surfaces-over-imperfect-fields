/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.HeightCover
public import Surfaces.Eff.SmoothSection

/-! # The resolved height-one change

Package the morphisms and divisor representatives together so the
same construction can be used for both Albanese cases.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {p : ℕ}

structure ResolvedChange (h : RegularSurface k X) (p : ℕ) (ω : InvertibleSheaf X) where
  b : HeightCover k X p
  D : SchemeWeilDivisor b.Y
  formula : CoverFormula h b (mk ω) D
  A : Desingularization (b.Y ↘ Spec (.of b.F))
  minimal : A.Minimal
  Ω : InvertibleSheaf A.Y
  canonical : IsCanonical b.F A.Y Ω
  K : SchemeWeilDivisor A.Y
  rep : A.regular.line K = mk Ω
  E : SchemeWeilDivisor A.Y
  cycle : let _ := A.regular.integral
          CanonicalCycle A.regular A.σ p K (strict A.σ D) E (pullback A.σ (pullback b.f (mk ω)))

variable {h : RegularSurface k X} {ω : InvertibleSheaf X}

theorem Witness.resolve [Fact p.Prime] [CharP k p] {K : Type u} [Field K] [Algebra k K]
    (w : Witness h p K)
    (th : ∀ (F : Type u) [Field F] [CharP F p], ResolutionTheory F)
    (can : IsCanonical k X ω) (num : NumTrivial k X (LineBundleClass.mk ω)) :
    Nonempty (ResolvedChange h p ω) := by
  obtain ⟨b, D, formula⟩ := w.cover can
  have := b.characteristic
  obtain ⟨A, Ω, K, E, min, canS, rep, c⟩ := formula.boundary.resolve (th b.F)
    (b.dimension h) (b.ample h) b.constants (b.pull h num)
  exact ⟨b, D, formula, A, min, Ω, canS, K, rep, E, c⟩

theorem resolved_change [Fact p.Prime] [CharP k p] (test : RootNormality k p)
    (th : ∀ (F : Type u) [Field F] [CharP F p], ResolutionTheory F)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) : Nonempty (ResolvedChange h p ω) := by
  obtain ⟨K, field, alg, w⟩ := exists_witness test (Fact.out (p := p.Prime)).one_lt h nn
  exact w.resolve th can num

theorem resolved_nonreduced [Fact p.Prime] [CharP k p]
    (th : ∀ (F : Type u) [Field F] [CharP F p], ResolutionTheory F)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (bad : ¬ GeometricallyReduced (X ↘ Spec (.of k))) : Nonempty (ResolvedChange h p ω) := by
  have := h.integral
  obtain ⟨F, field, alg, fin, base, no⟩ :=
    Canonical.finite_obstruction (Fact.out (p := p.Prime)).one_lt bad
  have w : Witness h p F := ⟨fin, base, fun yes ↦ (bad yes).elim, fun _ ↦ no⟩
  exact w.resolve th can num

/-- A surface with negative canonical intersection with an ample
class either has trivial Albanese or has a ruling of negative degree. -/
@[expose] def NegativeAlternative (F : Type u) [Field F] : Prop :=
  ∀ {S : Scheme.{u}} [S.Over (Spec (.of F))] (s : RegularSurface F S)
    (Ω : InvertibleSheaf S) (K H : SchemeWeilDivisor S), IsCanonical F S Ω →
    s.line K = mk Ω → (s.line H).IsAmple → s.pairing K H < 0 →
      TrivialAlbanese F S ∨ Nonempty (NegativeRuling F S K)

namespace ResolvedChange

variable (m : ResolvedChange h p ω)

theorem square :
    (m.A.σ ≫ m.b.f) ≫ (X ↘ Spec (.of k)) = (m.A.Y ↘ Spec (.of m.b.F)) ≫ m.b.v := by
  rw [Category.assoc, m.b.comm, ← Category.assoc]
  exact congrArg (· ≫ m.b.v) m.A.comm

theorem ruling (alt : NegativeAlternative m.b.F) (hp : 1 < p) (nt : ¬ TrivialAlbanese k X) :
    Nonempty (NegativeRuling m.b.F m.A.Y m.K) := by
  have := m.A.regular.integral
  have := h.integral
  obtain ⟨H, amp, neg⟩ := m.cycle.negative hp
  exact (alt m.A.regular m.Ω m.K H m.canonical m.rep amp neg).resolve_left fun t ↦
    nt (t.descend h.constants (m.A.σ ≫ m.b.f) m.b.v m.square)

theorem pull {L : LineBundleClass X} (num : NumTrivial k X L) :
    NumTrivial m.b.F m.A.Y (pullback m.A.σ (pullback m.b.f L)) := by
  have := m.A.regular.proper
  exact (m.b.pull h num).map m.A.σ m.A.comm

theorem descend {L : LineBundleClass X} (t : pullback m.A.σ (pullback m.b.f L) = 1) :
    L ^ p = 1 := by
  have := m.A.regular.integral
  exact m.b.descend h (modification_injective m.A.σ (by rw [t, pullback_one]))

end ResolvedChange

end Surfaces.Eff
