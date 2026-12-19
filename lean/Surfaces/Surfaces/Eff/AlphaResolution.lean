/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlphaFormula
public import Surfaces.Eff.PullMultiples

/-! # A minimal resolution of the normal root cover
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification

scoped instance model_noetherian {k : Type u} [Field k] (A : Model k) :
    AlgebraicGeometry.IsNoetherian A.X := by
  have := A.regular.proper
  exact isNoetherian_of_finiteType (A.X ↘ Spec (.of k))

variable {k : Type u} [Field k] {A : Model k} {p : ℕ} {T : SchemeWeilDivisor A.X}

structure AlphaResolution (A : Model k) {T : SchemeWeilDivisor A.X}
    (c : AlphaCover k p T) where
  R : Desingularization (c.b.Y ↘ Spec (.of c.b.F))
  minimal : R.Minimal
  Ω : InvertibleSheaf R.Y
  canonical : IsCanonical c.b.F R.Y Ω
  K : SchemeWeilDivisor R.Y
  rep : R.regular.line K = mk Ω
  B : SchemeWeilDivisor R.Y
  eff : ∀ i, 0 ≤ B i
  lift : R.regular.line (K + B) =
    pullback R.σ (pullback c.b.f (A.regular.line (A.K - (p - 1) • T)))
  primitive : B = 0 → c.Primitive

theorem AlphaCover.resolve [Fact p.Prime] [CharP k p] (c : AlphaCover k p T)
    (th : ResolutionTheory c.b.F) (can : CanonicalModel A) :
    Nonempty (AlphaResolution A c) := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨ω, dual, line⟩ := can
  obtain ⟨C, b, prim⟩ := c.formula A.regular dual line
  have := c.b.proper
  have amp := c.b.ample A.regular
  obtain ⟨Z⟩ := th.resolve (Y := c.b.Y) (c.b.dimension A.regular) amp c.b.constants
  obtain ⟨R, -, -, min⟩ := Z.exists_minimal
  obtain ⟨Ω, can⟩ := th.canonical R.regular
  have := R.regular.integral
  obtain ⟨K, E, rep, -, eff, lift⟩ := b.lift R th.restrict amp min can
  have strict := (strict_part R b.1).effective
  have pos := scaled_effective strict (p - 1)
  refine ⟨R, min, Ω, can, K, rep, _, fun i ↦ add_nonneg (pos i) (eff i), lift, ?_⟩
  intro z
  apply prim
  apply strict_injective R.σ
  rw [map_zero]
  ext i
  have e := DFunLike.congr_fun z i
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, nsmul_eq_mul] at e
  have ne := strict i
  have ge := eff i
  have aux : (0 : ℤ) < ↑(p - 1) := by omega
  change (Modification.strict R.σ C) i = 0
  nlinarith

namespace AlphaResolution

variable {c : AlphaCover k p T} (r : AlphaResolution A c)

noncomputable abbrev model : Model c.b.F :=
  ⟨r.R.Y, inferInstance, r.R.regular, r.K, r.R.regular.serreTheory r.canonical r.rep⟩

theorem can : CanonicalModel r.model := ⟨r.Ω, r.canonical, r.rep⟩

noncomputable abbrev map : r.R.Y ⟶ A.X := r.R.σ ≫ c.b.f

theorem square : r.map ≫ (A.X ↘ Spec (.of k)) =
    (r.R.Y ↘ Spec (.of c.b.F)) ≫ c.b.v := by
  rw [map, Category.assoc, c.b.comm, ← Category.assoc]
  exact congrArg (· ≫ c.b.v) r.R.comm

theorem pull {L : LineBundleClass A.X} (num : NumTrivial k A.X L) :
    NumTrivial c.b.F r.R.Y (pullback r.map L) := by
  have := r.R.regular.proper
  have := A.regular.proper
  exact num.pull r.map c.b.v r.square

theorem inject {L : LineBundleClass A.X} (eq : pullback r.map L = 1) :
    pullback c.b.f L = 1 := by
  have := r.R.regular.integral
  apply modification_injective r.R.σ
  rw [pullback_one, pullback_comp]
  exact eq

end AlphaResolution

end Surfaces.Eff
