/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootConstants

/-! # A linear combination with a pole on the base

The differentiated relation is regular along the fiber up to the
boundary. Applying a linear functional to the constant derivatives
produces a function on the base with a pole. Both properties are
recorded as orders of rational functions.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Canonical RegularSurface

variable {k : Type u} [Field k] {X S Y B : Scheme.{u}} {p : ℕ}

section
variable [IsIntegral S] [IsNoetherian S]

/-- A rational section of the sheaf of a Weil divisor. -/
@[expose] def InSystem (D : SchemeWeilDivisor S) (x : S.functionField) : Prop :=
  x ≠ 0 → ∀ i : CodimensionOnePoint S, 0 ≤ S.ord x (i : S) + D i

variable [S.Over (Spec (.of k))] {s : RegularSurface k S} {μ : S ⟶ Y}
  [IsModification μ] [IsNoetherian Y] {K C E : SchemeWeilDivisor S}
  {L : LineBundleClass S} {d : Derivation ℤ S.functionField S.functionField}

theorem CanonicalCycle.constant_derivative (c : CanonicalCycle s μ p K C E L)
    (amp : ∃ l : LineBundleClass Y, l.IsAmple) (bound : BoundedAt μ ((p - 1) • C + E) d)
    (x : k) : InSystem ((p - 1) • C + E) (d (algebraMap k S.functionField x)) := by
  intro ne
  obtain ⟨P, line, ord⟩ := principal_order s (Units.mk0 _ ne)
  have z := (numTrivial_rows s).mp
    (show NumTrivial k S (s.line P) by rw [line]; exact numTrivial_one)
  have eff : ∀ i, 0 ≤ (P + ((p - 1) • C + E)) i := by
    apply effective_of_exceptional_rows s (μ := μ) amp
    · intro i nc
      rw [Finsupp.add_apply, ord]
      exact bound i nc _ (constant_mem (i : S) x) ne
    intro i cl
    rw [map_add, z, zero_add]
    have := c.min i cl
    have := c.row_eq i
    omega
  intro i
  have hi := eff i
  rw [Finsupp.add_apply, ord] at hi
  exact hi

end

theorem derivation_pow_zero {L : Type u} [Field L] [CharP L p] (d : Derivation ℤ L L) (x : L) :
    d (x ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

section

variable [IsIntegral S] [IsIntegral B] [IsNoetherian S] [S.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] (g : S ⟶ B) [IsDominant g]

omit [AlgebraicGeometry.IsNoetherian S] in
theorem pull_regular (x : S) {z : B.functionField} (reg : z ∈ ringAt (g x)) :
    g.functionFieldMap.hom z ∈ ringAt x := by
  obtain ⟨a, rfl⟩ := reg
  exact ⟨g.stalkMap x a, (g.functionFieldMap_algebraMap_stalk x a).symm⟩

/-- Data obtained from one nonzero absolute differential of a constant. -/
structure PoleData (k : Type u) [Field k] [S.Over (Spec (.of k))] [B.Over (Spec (.of k))]
    (g : S ⟶ B) [IsDominant g] (μ : S ⟶ Y) (D : SchemeWeilDivisor S) (b : B) where
  ι : Type u
  fintype : Fintype ι
  x : ι → S.functionField
  c : ι → B.functionField
  global : ∀ j, InSystem D (x j)
  regular : let _ := fintype
            ∀ i : CodimensionOnePoint S, g i = b → ¬ IsClosed {μ (i : S)} →
              let z := ∑ j, g.functionFieldMap.hom (c j) * x j
              z ≠ 0 → 0 ≤ S.ord z (i : S) + D i
  dual : S.functionField →ₗ[k] k
  pole : let _ := fintype; (∑ i, dual (x i) • c i) ∉ ringAt b

instance {g : S ⟶ B} [IsDominant g] {μ : S ⟶ Y} {D : SchemeWeilDivisor S} {b : B}
    (w : PoleData k g μ D b) : Fintype w.ι := w.fintype

omit [AlgebraicGeometry.IsNoetherian S] in
theorem derivative_sum [CharP S.functionField p] (over : g ≫ B ↘ Spec (.of k) =
    S ↘ Spec (.of k)) (d : Derivation ℤ S.functionField S.functionField)
    {ι : Type*} [Fintype ι] (v : ι → k) (z : ι → B.functionField) :
    d (g.functionFieldMap.hom (powerSum p z v)) =
      ∑ i, g.functionFieldMap.hom (z i ^ p) * d (algebraMap k S.functionField (v i)) := by
  have : g.IsOver (Spec (.of k)) := ⟨over⟩
  change d (g.functionFieldMap.hom (∑ i, v i • z i ^ p)) = _
  simp only [map_sum, Algebra.smul_def, map_mul, map_pow]
  simp only [Derivation.leibniz, derivation_pow_zero (p := p), smul_eq_mul, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun u ↦ g.functionFieldMap.hom (z i) ^ p * d u)
    (g.functionFieldMap_algebraMap k (v i))

end

variable [X.Over (Spec (.of k))] {h : RegularSurface k X} {ω : InvertibleSheaf X}
  [Fact p.Prime] [CharP k p]

theorem ResolvedChange.pole_data (m : ResolvedChange h p ω) (roots : FullRoots m.b)
    (r : NegativeRuling m.b.F m.A.Y m.K) {b : r.B} (w : PoleRelation m.b.F p b) :
    let _ := m.A.regular.integral
    let _ := m.A.regular.proper
    let _ := isNoetherian_of_finiteType (m.A.Y ↘ Spec (.of m.b.F))
    Nonempty (PoleData m.b.F r.g m.A.σ m.delta b) := by
  intro _ _ _
  have := m.b.characteristic
  have := charP_of_injective_ringHom (algebraMap m.b.F m.A.Y.functionField).injective p
  obtain ⟨a, ne, detect⟩ := w.detects (Fact.out : p.Prime).pos
  obtain ⟨d, nz, bound⟩ := m.detect roots ne
  obtain ⟨l, one⟩ := Module.Projective.exists_dual_eq_one m.b.F nz
  let δ := l.compDer (d.compAlgebraMap m.b.F)
  obtain ⟨v, hv, pole⟩ := detect δ (show l (d _) ≠ 0 from one.trans_ne one_ne_zero)
  refine ⟨w.ι, w.fintype, fun j ↦ d (algebraMap m.b.F m.A.Y.functionField (v j)),
    fun j ↦ w.z j ^ p, fun j ↦ m.cycle.constant_derivative (m.b.ample h) bound (v j),
    ?_, l, pole⟩
  intro _ i hi nc z q
  have mem := pull_regular r.g (i : m.A.Y)
    (show powerSum p w.z v ∈ ringAt (r.g i) by rw [hi]; exact hv)
  have e : z = d (r.g.functionFieldMap.hom (powerSum p w.z v)) :=
    (derivative_sum r.g r.base d v w.z).symm
  rw [e] at q ⊢
  exact bound i nc _ mem q

end Surfaces.Eff
