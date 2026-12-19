/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FlatBasis
public import Surfaces.Eff.FlatOnly

/-! # Excluding the genus-one ruling

Write every derivative in the short basis of global sections. The
saturation estimate makes its transformed coefficients regular at
the bad point, contradicting the detected pole.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Canonical

variable {k : Type u} [Field k] {S B Y : Scheme.{u}}

section

variable [IsIntegral S] [IsNoetherian S] [IsIntegral B]
  [S.Over (Spec (.of k))] [B.Over (Spec (.of k))]
  {g : S ⟶ B} [IsDominant g] {μ : S ⟶ Y} {D : SchemeWeilDivisor S} {b : B}
  (w : PoleData k g μ D b) (over : g ≫ B ↘ Spec (.of k) = S ↘ Spec (.of k))
  {ι : Type*} [Fintype ι] {x : ι → S.functionField}

include w over in
theorem PoleData.expand (span : ∀ z, InSystem D z → ∃ u : ι → k, ∑ t, u t • x t = z) :
    ∃ v : ι → B.functionField,
      genericSum g x v = ∑ l, g.functionFieldMap.hom (w.c l) * w.x l ∧
      ¬ ∀ t, v t ∈ ringAt b := by
  have : g.IsOver (Spec (.of k)) := ⟨over⟩
  choose u hu using fun l ↦ span _ (w.global l)
  let v (t) := ∑ l, u l t • w.c l
  refine ⟨v, ?_, fun all ↦ w.pole ?_⟩
  · simp only [genericSum, v, ← hu, map_sum, Finset.mul_sum, Finset.sum_mul,
      Algebra.smul_def, map_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun t _ ↦ by
      rw [g.functionFieldMap_algebraMap k]
      ring
  have rel : ∑ l, w.dual (w.x l) • w.c l = ∑ t, w.dual (x t) • v t := by
    simp only [← hu, map_sum, map_smul, v, Finset.smul_sum, Finset.sum_smul,
      smul_eq_mul, mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [smul_comm]
  rw [rel]
  exact (ringAt b).sum_mem fun t _ ↦ by
    rw [Algebra.smul_def]
    exact (ringAt b).mul_mem (constant_mem b _) (all t)

end

theorem FlatRuling.no_pole {A : Model k} {r : NegativeRuling k A.X A.K}
    {D : SchemeWeilDivisor A.X} (a : FlatRuling A r) (eff : ∀ i, 0 ≤ D i)
    (num : NumTrivial k A.X (A.regular.line (A.K + D)))
    {μ : A.X ⟶ Y} (clear : ∀ i : CodimensionOnePoint A.X, ¬ IsClosed {μ (i : A.X)})
    (j : CodimensionOnePoint r.B) (w : PoleData k r.g μ D (j : r.B)) : False := by
  obtain ⟨n, x, small, sec, lin, span⟩ := a.short_basis eff num j
  obtain ⟨v, eq, pole⟩ := w.expand r.base span
  obtain ⟨i, ij⟩ := r.above A.serre j
  have cl : IsClosed {r.g (i : A.X)} := ij.symm ▸ codim_closed k j
  have reg : OrderGe i 0 (genericSum r.g x v) := by
    rw [eq]
    intro nz
    have h := w.regular i ij (clear i) nz
    rwa [a.no_vertical eff (a.orthogonal num) cl, add_zero] at h
  exact pole fun t ↦ (mem_localRing_iff j _).mpr (a.saturated eff num ij sec lin small reg t)

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] {p : ℕ} [Fact p.Prime] [CharP k p]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {L : LineBundleClass X}

theorem ResolvedChange.full_power (m : ResolvedChange h p ω) (roots : FullRoots m.b)
    (geom : SurfaceGeometryIn.{u} p) (can : IsCanonical k X ω)
    (num : NumTrivial k X (LineBundleClass.mk ω)) (line : NumTrivial k X L)
    (abel : CurveAbel m.b.F) (test : let _ := m.b.characteristic; RootNormality m.b.F p)
    (tr : TrivialAlbanese m.b.F m.A.Y) : L ^ p = 1 := by
  have := m.A.regular.integral
  have := m.A.regular.proper
  have := isNoetherian_of_finiteType (m.A.Y ↘ Spec (.of m.b.F))
  by_contra bad
  obtain ⟨r, a, j, ⟨w⟩⟩ := m.flat_only roots geom can num line bad abel test tr
  exact a.no_pole m.cycle.full_effective m.delta_num (m.flat_clear r a) j w

end Surfaces.Eff
