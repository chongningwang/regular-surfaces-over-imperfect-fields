/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.Ruling
public import Surfaces.Red.Models.ExceptionalCurves.Negativity

/-! # Recovering support and special fiber data from a horizontal section -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface

universe u

variable {l : Type u} [Field l] {A B : Model l} {Z : Scheme.{u}} {σ : A.X ⟶ Z}
  {p : ℕ}
  {ι : Type u} [Fintype ι] [DecidableEq ι] {r : Model.CurveRuling A B}

section

variable {R : NumericalResolution A.regular p ι}

/-- Ruling data used after the numerical section argument. Only intersections
on exceptional primes are needed from the resolution. -/
structure NumericalSection (r : Model.CurveRuling A B) (σ : A.X ⟶ Z)
    (R : NumericalResolution A.regular p ι) where
  canonical : R.K = A.K
  closed : ∀ i, IsClosed {σ (R.e i : A.X)}
  sectionIso : IsIso ((prime (R.e R.o)).subschemeι ≫ r.f)
  vertical : ∀ i, i ≠ R.o → Contracted r.f (R.e i)
  general : CodimensionOnePoint A.X
  fiber : R.F = Finsupp.single general 1
  fiberVertical : Contracted r.f general
  fiberOrthogonal : ∀ t, Contracted r.f t → row A.regular t R.F = 0
  W : SchemeWeilDivisor A.X
  effective : 0 ≤ W
  residual : ∀ t ∈ W.support, Contracted r.f t
  offSection : W (R.e R.o) = 0
  formula : ∀ t, row A.regular t (R.K + (p - 1) • R.F + exceptional R.e R.m + W) = 0

namespace NumericalSection

variable (S : NumericalSection r σ R)

def boundary := (p - 1) • R.F + exceptional R.e R.m + S.W

private theorem components (t : CodimensionOnePoint A.X) (mem : t ∈ S.boundary.support)
    (zero : S.W t = 0) : t = S.general ∨ ∃ i, R.e i = t := by
  by_contra! miss
  apply Finsupp.mem_support_iff.mp mem
  simp [boundary, S.fiber, exceptional, Ne.symm miss.1, miss.2, zero]

private theorem positive : 0 ≤ S.boundary := by
  have pos : 0 ≤ R.F := by rw [S.fiber]; exact Finsupp.single_nonneg.mpr one_pos.le
  exact add_nonneg (add_nonneg (nsmul_nonneg pos _) (Finset.sum_nonneg fun i _ ↦
    Finsupp.single_nonneg.mpr (Int.natCast_nonneg _))) S.effective

private theorem member : R.e R.o ∈ S.boundary.support := by
  have e : exceptional R.e R.m (R.e R.o) = R.m R.o := by
    rw [exceptional, Finsupp.finsetSum_apply, Finset.sum_eq_single R.o]
    · exact Finsupp.single_eq_same
    · exact fun j _ ne ↦ Finsupp.single_eq_of_ne (Ne.symm (R.e.injective.ne ne))
    · simp
  have h : 0 ≤ R.F := by rw [S.fiber]; exact Finsupp.single_nonneg.mpr one_pos.le
  apply Finsupp.mem_support_iff.mpr
  rw [boundary, Finsupp.add_apply, Finsupp.add_apply, e]
  exact (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (nsmul_nonneg h _ _)
    (by exact_mod_cast R.positive)) (S.effective _)).ne'

/-- If the residual intersections vanish, the vertical remainder has zero
intersection with both the general fiber and every exceptional prime over P. -/
private theorem residual_zero (hv : ∀ i, R.v i = 0) (t : S.boundary.support)
    (zero : S.W t = 0) : row A.regular t S.W = 0 := by
  rcases S.components t t.property zero with hg | ⟨i, hi⟩
  · rw [row, hg, ← S.fiber, pairing_comm]
    have decomp : S.W = ∑ i ∈ S.W.support, S.W i • Finsupp.single i (1 : ℤ) := by
      simp only [Finsupp.smul_single, Int.zsmul_eq_mul, mul_one]
      exact (Finsupp.sum_single S.W).symm
    rw [decomp, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have z := S.fiberOrthogonal i (S.residual i hi)
    unfold row at z
    rw [map_smul, LinearMap.smul_apply, z, smul_zero]
  · rw [← hi]
    have eq := R.formula_at i
    rw [smul_add, map_add, map_add, map_add, map_nsmul, map_nsmul, R.residual, hv] at eq
    have total := S.formula (R.e i)
    simp only [map_add, map_nsmul] at total
    simp only [Nat.cast_zero, smul_zero, add_zero] at eq
    rwa [eq, zero_add] at total

private theorem no_edge (hv : ∀ i, R.v i = 0) (t v : S.boundary.support)
    (zero : S.W t = 0) (nz : S.W v ≠ 0) : ¬ 0 < A.regular.entry t v := by
  intro edge
  have decomp : S.W = ∑ i ∈ S.W.support, Finsupp.single i (S.W i) :=
    (Finsupp.sum_single S.W).symm
  have eq := S.residual_zero hv t zero
  rw [decomp, map_sum] at eq
  refine (ne_of_gt ?_) eq
  apply Finset.sum_pos'
  · intro i hi
    have ne : t.val ≠ i := fun e ↦ Finsupp.mem_support_iff.mp hi (e ▸ zero)
    rw [row, pairing_single, one_mul]
    exact mul_nonneg (S.effective i) (A.regular.entry_facts ne).2
  · refine ⟨v, Finsupp.mem_support_iff.mpr nz, ?_⟩
    rw [row, pairing_single, one_mul]
    exact mul_pos (lt_of_le_of_ne (S.effective v) (Ne.symm nz)) edge

private theorem recover :
    exceptional (Function.Embedding.subtype fun t ↦ t ∈ S.boundary.support)
      (fun i ↦ if S.W i = 0 then 0 else (S.W i).toNat) = S.W := by
  classical
  have sub : S.W.support ⊆ S.boundary.support := by
    intro t ht
    have pos := lt_of_le_of_ne (S.effective t) (Ne.symm (Finsupp.mem_support_iff.mp ht))
    have F : 0 ≤ R.F := by rw [S.fiber]; exact Finsupp.single_nonneg.mpr one_pos.le
    have ge : 0 ≤ (p - 1) • R.F + exceptional R.e R.m :=
      add_nonneg (nsmul_nonneg F _) (Finset.sum_nonneg fun i _ ↦
        Finsupp.single_nonneg.mpr (Int.natCast_nonneg _))
    exact Finsupp.mem_support_iff.mpr (add_pos_of_nonneg_of_pos (ge t) pos).ne'
  have decomp : ∑ i ∈ S.boundary.support, Finsupp.single i (S.W i) = S.W := by
    rw [← Finset.sum_subset sub (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
    exact Finsupp.sum_single S.W
  rw [← Finset.sum_attach] at decomp
  refine Eq.trans ?_ decomp
  unfold exceptional
  rw [Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change Finsupp.single i.val (↑(if S.W i = 0 then 0 else (S.W i).toNat) : ℤ) = _
  split
  · rename_i h
    simp [h]
  · rw [Int.toNat_of_nonneg (S.effective i)]

/-- Obtain the exact support partition used by the numerical proof. -/
theorem support [DecidableEq ↥S.boundary.support] (hist : RuledSupports l) :
    Nonempty (R.Support ↥S.boundary.support) := by
  classical
  have eq (t) : row A.regular t (A.K + S.boundary) = 0 := by
    simpa only [boundary, S.canonical, add_assoc] using S.formula t
  have graph := hist r S.boundary S.positive eq _ S.member S.sectionIso (by
    intro t ht ne
    by_cases zero : S.W t = 0
    · rcases S.components t ht zero with e | ⟨i, rfl⟩
      · exact e.symm ▸ S.fiberVertical
      · exact S.vertical i (fun he ↦ ne (congrArg R.e he))
    exact S.residual t (Finsupp.mem_support_iff.mpr zero))
  refine ⟨⟨Function.Embedding.subtype _, ⟨_, S.member⟩, fun i ↦ S.W i = 0,
    inferInstance, ?_, graph, ?_, fun i ↦ (S.W i).toNat, ?_⟩⟩
  · exact S.offSection
  · intro hv i j edge
    refine ⟨fun hi ↦ by_contra fun hj ↦ S.no_edge hv i j hi hj edge,
      fun hj ↦ by_contra fun hi ↦ S.no_edge hv j i hj hi ?_⟩
    rwa [entry_comm]
  · intro t
    rw [S.recover]
    exact S.formula t

include S in
/-- The special fiber identities come from the ruling. Relative minimality
supplies the sign of the canonical degree on the exceptional curves. -/
theorem reducible (fibers : RuledFibers l)
    (minimal : ∀ i, ¬ (curveGenus l (R.e i) = 0 ∧
      A.regular.entry (R.e i) (R.e i) = -weight l (R.e i))) (i : ι) (ne : i ≠ R.o)
    (meet : ((prime (R.e i)).subschemeι ⁻¹' (prime (R.e R.o)).support).Nonempty) :
    Nonempty R.Reducible := by
  obtain ⟨T, _⟩ := fibers r _ _ S.sectionIso (S.vertical i ne) (R.negative i) meet
  refine ⟨⟨T.degree, T.pos, T.components, T.mult, T.positive, T.neighbor, ?_,
    fun t ht ↦ S.fiberOrthogonal t (T.vertical t ht), ?_, ?_, ?_⟩⟩
  · intro t ht
    simpa only [A.regular.entry_comm t] using T.orthogonal t (T.vertical t ht)
  · exact fun j ↦ minimal_degree R.serre _ (R.negative j) (minimal j)
  · rw [S.canonical]
    exact T.canonical
  · intro j
    split
    · subst j
      exact T.sectionDegree
    · rename_i hj
      exact T.orthogonal _ (S.vertical j hj)

end NumericalSection

end

variable {m : SchemeWeilDivisor Z → LineBundleClass Z}
  {R : Resolution A.regular p ι σ m}

/-- The section, one general fiber and the residual vertical divisor of §4.
No connectivity or reducible fiber is required of the anticanonical support. -/
structure RuledSection (r : Model.CurveRuling A B) (R : Resolution A.regular p ι σ m) where
  canonical : R.K = A.K
  closed : ∀ i, IsClosed {σ (R.e i : A.X)}
  sectionIso : IsIso ((prime (R.e R.o)).subschemeι ≫ r.f)
  vertical : ∀ i, i ≠ R.o → Contracted r.f (R.e i)
  general : CodimensionOnePoint A.X
  fiber : R.F = Finsupp.single general 1
  fiberVertical : Contracted r.f general
  pull : ∃ L, A.regular.line R.F = LineBundleClass.pullback r.f L
  W : SchemeWeilDivisor A.X
  effective : 0 ≤ W
  residual : ∀ t ∈ W.support, Contracted r.f t
  offSection : W (R.e R.o) = 0
  formula : ∀ t, row A.regular t (R.K + (p - 1) • R.F + exceptional R.e R.m + W) = 0

namespace RuledSection

variable (S : RuledSection r R)

/-- Forget the global pullback representatives in the original formulation. -/
abbrev numerical : NumericalSection r σ R.numerical :=
  ⟨S.canonical, S.closed, S.sectionIso, S.vertical, S.general, S.fiber, S.fiberVertical,
    fun _ vertical ↦ vertical.zero S.pull.choose_spec, S.W, S.effective, S.residual,
    S.offSection, S.formula⟩

abbrev boundary := S.numerical.boundary

/-- Obtain the exact support partition used by the numerical proof. -/
theorem support [DecidableEq ↥S.boundary.support] (hist : RuledSupports l) :
    Nonempty (R.Support ↥S.boundary.support) :=
  S.numerical.support hist

include S in
/-- The special fiber identities come from the ruling. Relative minimality
supplies the sign of the canonical degree on the exceptional curves. -/
theorem reducible (fibers : RuledFibers l)
    (minimal : ∀ i, ¬ (curveGenus l (R.e i) = 0 ∧
      A.regular.entry (R.e i) (R.e i) = -weight l (R.e i))) (i : ι) (ne : i ≠ R.o)
    (meet : ((prime (R.e i)).subschemeι ⁻¹' (prime (R.e R.o)).support).Nonempty) :
    Nonempty R.Reducible :=
  S.numerical.reducible fibers minimal i ne meet

end RuledSection
end Surfaces.Red
