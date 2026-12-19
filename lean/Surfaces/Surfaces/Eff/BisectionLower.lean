/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BisectionDegree
public import Surfaces.Eff.HeightAlbanese
public import Surfaces.Eff.PoleDegree

/-! # A fixed bisection has Euler characteristic at least two

If all its sections are constant, a pole relation forces the entire
fiber over a nonrational point to lie below the boundary.
Minimality controls the components missed by the derivation.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Canonical

variable {k : Type u} [Field k] {S B Y : Scheme.{u}}

section

variable [IsIntegral S] [IsNoetherian S] [S.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsNormalScheme B] [IsNoetherian B]
  {s : RegularSurface k S} {g : S ⟶ B} [IsDominant g] {μ : S ⟶ Y}
  {D F : SchemeWeilDivisor S} {b : B}

theorem PoleData.constant_fiber (w : PoleData k g μ D b)
    (over : g ≫ B ↘ Spec (.of k) = S ↘ Spec (.of k))
    (const : ∀ {x}, InSystem D x → ∃ a : k, algebraMap k S.functionField a = x)
    (eff : ∀ i, 0 ≤ D i) (cl : IsClosed {b})
    (c : CurvePull s g (primeDiv ⟨b, closed_codim k cl⟩) F)
    (i : CodimensionOnePoint S) (nc : ¬ IsClosed {μ (i : S)}) : F i ≤ D i := by
  have : g.IsOver (Spec (.of k)) := ⟨over⟩
  by_cases eq : g i = b
  swap
  · rw [Finsupp.notMem_support_iff.mp (mt (c.support i).mp eq)]
    exact eff i
  let j : CodimensionOnePoint B := ⟨b, closed_codim k cl⟩
  choose a ha using fun t ↦ const (w.global t)
  let z := ∑ t, a t • w.c t
  have pole : z ∉ ringAt b := by
    intro mem
    apply w.pole
    have rel (t) : w.dual (w.x t) = w.dual 1 * a t := by
      rw [← ha t, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
    simp only [rel, mul_smul, ← Finset.smul_sum]
    rw [Algebra.smul_def]
    exact (ringAt b).mul_mem (constant_mem b _) mem
  have nz : z ≠ 0 := fun hz ↦ pole (hz.symm ▸ (ringAt b).zero_mem)
  have neg : B.ord z (j : B) < 0 := lt_of_not_ge fun h ↦ pole ((mem_localRing_iff j _).mpr h)
  have sum : ∑ t, g.functionFieldMap.hom (w.c t) * w.x t = g.functionFieldMap.hom z := by
    simp only [z, Algebra.smul_def, map_sum, map_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [g.functionFieldMap_algebraMap k, ha, mul_comm]
  have reg := w.regular i eq nc
  dsimp only at reg
  rw [sum] at reg
  have low := reg ((map_ne_zero_iff _ g.functionFieldMap.hom.injective).mpr nz)
  obtain ⟨e, pos, mult, scale⟩ := c.special i j eq
  rw [scale] at low
  rw [mult, primeDiv, Finsupp.single_eq_same, mul_one]
  nlinarith

end

namespace FixedBisection

variable {A : Model k} {r : NegativeRuling k A.X A.K}
  {D P F : SchemeWeilDivisor A.X} {i : CodimensionOnePoint A.X} (f : FixedBisection A r D i)
  {μ : A.X ⟶ Y} [IsModification μ] [IsNoetherian Y]
  (amp : ∃ M : LineBundleClass Y, M.IsAmple)
  (minimal : ∀ j : CodimensionOnePoint A.X, IsClosed {μ (j : A.X)} → 0 ≤ row A.regular j A.K)

include f amp minimal

theorem bound_off {W : SchemeWeilDivisor r.B} (line : A.regular.line P = 1)
    (c : CurvePull A.regular r.g W F) (eff : 0 ≤ W)
    (le : ∀ j : CodimensionOnePoint A.X, ¬ IsClosed {μ (j : A.X)} → F j ≤ (D + P) j) :
    baseDegree k W ≤ weight k i - (curveGenus k i : ℤ) := by
  apply f.pull_bound line c eff
  apply sub_nonneg.mp
  apply effective_of_exceptional_rows A.regular (μ := μ) amp
  · intro j nc
    rw [Finsupp.sub_apply]
    exact sub_nonneg.mpr (le j nc)
  intro j cl
  have z := (numTrivial_rows A.regular).mp f.canonical j
  rw [map_add] at z
  have z' := (numTrivial_rows A.regular).mp
    (show NumTrivial k A.X (A.regular.line P) by rw [line]; exact numTrivial_one) j
  have := c.nef r.base (SchemeWeilDivisor.relativeDegree_nonneg _ eff) j
  rw [map_sub, map_add, z']
  have := minimal j cl
  omega

theorem lower {p : ℕ} [Fact p.Prime] [CharP k p] {b : r.B}
    (gen : 0 < Scheme.genus k r.B) (rel : PoleRelation k p b) (w : PoleData k r.g μ D b) :
    2 ≤ weight k i - (curveGenus k i : ℤ) := by
  by_contra! low
  let j : CodimensionOnePoint r.B := ⟨b, closed_codim k rel.closed⟩
  obtain ⟨F, c⟩ := curve_pull A.regular r.g (primeDiv j)
  have le := w.constant_fiber r.base (fun s ↦ f.constant gen (by omega) s)
    f.effective rel.closed c
  have h := f.bound_off amp minimal A.regular.line_zero c
    (Finsupp.single_nonneg.mpr zero_le_one) (by rw [add_zero]; exact le)
  rw [base_point_degree] at h
  have d : 2 ≤ (r.B ↘ Spec (.of k)).residueDegree j := rel.degree (Fact.out : p.Prime).pos
  omega

end FixedBisection

end Surfaces.Eff
