/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.TotalTransforms
public import Surfaces.Eff.ClosedFiber

/-! # Incidence of centres on a ruled surface (Geonormal, Proposition 7.5)

A later exceptional divisor that shares a component with an earlier total transform
lies below it coefficientwise. The same argument applies to the complement of that
transform in a fibre. This gives both proximity inequalities.
-/

public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal

universe u
variable {k : Type u} [Field k] {A B : Model k}

namespace Transform

/-- Either the new divisor is contained in the old one or their supports have no
common prime component. -/
@[expose] def Nested {X : Scheme.{u}} (D E : SchemeWeilDivisor X) : Prop :=
  E ≤ D ∨ ∀ i, D i = 0 ∨ E i = 0

theorem Nested.le {X : Scheme.{u}} {D E : SchemeWeilDivisor X} (h : Nested D E)
    (i : CodimensionOnePoint X) (d : D i ≠ 0) (e : E i ≠ 0) : E ≤ D :=
  h.resolve_right fun sep ↦ (sep i).elim d e

variable (s : Model.Step A B)

private theorem strictCoeff (D : SchemeWeilDivisor B.X) (j) :
    pull s D (s.data.strict j) = D j := DFunLike.congr_fun (push s D) j

private theorem newPrime {D : SchemeWeilDivisor A.X} (eff : 0 ≤ D) :
    Nested D (exceptional s) := by
  classical
  by_cases h : D s.data.e = 0
  · right
    intro i
    by_cases hi : i = s.data.e
    · exact .inl (hi ▸ h)
    · exact .inr (Finsupp.single_eq_of_ne hi)
  left
  intro i
  have := eff i
  simp only [exceptional, Finsupp.single_apply]
  split
  · next hi => subst i; change 0 ≤ D s.data.e at this; omega
  · exact this

/-- Two effective divisors without a common component and with zero intersection
cannot both acquire the new exceptional component. -/
private theorem separate {D E : SchemeWeilDivisor B.X} (one : weight k s.data.e = 1)
    (d : 0 ≤ D) (e : 0 ≤ E) (sep : ∀ i, D i = 0 ∨ E i = 0)
    (zero : B.regular.pairing D E = 0) :
    pull s D s.data.e = 0 ∨ pull s E s.data.e = 0 := by
  let strip (T : SchemeWeilDivisor B.X) :=
    pull s T - (pull s T s.data.e) • exceptional s
  have off (T) : strip T s.data.e = 0 := by simp [strip, exceptional]
  have atStrict (T j) : strip T (s.data.strict j) = T j := by
    simp [strip, exceptional, strictCoeff, Finsupp.single_eq_of_ne (s.data.separate j)]
  have pos (T) (h : 0 ≤ T) (i) : 0 ≤ strip T i := by
    rcases s.data.cover i with rfl | ⟨j, rfl⟩
    · rw [off]
    · rw [atStrict]; exact h j
  have bound : 0 ≤ A.regular.pairing (strip D) (strip E) := by
    rw [expand_left]
    refine Finset.sum_nonneg fun i hi ↦ mul_nonneg (pos _ d i) (away_nonneg _ (pos _ e) ?_)
    have ne := Finsupp.mem_support_iff.mp hi
    rcases s.data.cover i with rfl | ⟨j, rfl⟩
    · exact off E
    rw [atStrict] at ne ⊢
    exact (sep j).resolve_left ne
  have cross : A.regular.pairing (pull s D) (exceptional s) = 0 := by
    rw [pairing_comm, orthogonal]
  simp only [strip, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, pair, zero, cross, orthogonal, square s one, mul_zero, sub_zero,
    mul_neg, mul_one, zero_sub, neg_neg] at bound
  have pd := effective s (D := D) (fun i ↦ d i) s.data.e
  have pe := effective s (D := E) (fun i ↦ e i) s.data.e
  by_contra! bad
  have := mul_pos (pe.lt_of_ne bad.2.symm) (pd.lt_of_ne bad.1.symm)
  omega

theorem nestedPull {D E : SchemeWeilDivisor B.X} (one : weight k s.data.e = 1)
    (d : 0 ≤ D) (e : 0 ≤ E) (zero : B.regular.pairing D E = 0) (h : Nested D E) :
    Nested (pull s D) (pull s E) := by
  rcases h with le | sep
  · exact .inl (monotone s le)
  right
  intro i
  rcases s.data.cover i with rfl | ⟨j, rfl⟩
  · exact separate s one d e sep zero
  rw [strictCoeff, strictCoeff]
  exact sep j

end Transform

namespace PointSequence
open Transform

variable (t : PointSequence A B)

/-- Test any effective divisor orthogonal to the entire sequence against each centre. -/
theorem nestedFibre {F : SchemeWeilDivisor A.X} (eff : 0 ≤ F)
    (orth : ∀ L ∈ t.transforms, A.regular.pairing L F = 0) :
    ∀ L ∈ t.transforms, Nested F L := by
  induction t with
  | base => simp [transforms]
  | @step X Y Z s one t ih =>
    rw [transforms] at orth ⊢
    have eq : pull s (s.data.push F) = F := by
      rw [decompose s one, row, orth _ (by simp), zero_smul, add_zero]
    have pos : 0 ≤ s.data.push F := fun i ↦ eff (s.data.strict i)
    have prev (L) (hl : L ∈ t.transforms) : Y.regular.pairing L (s.data.push F) = 0 := by
      rw [← pair s, eq]
      exact orth _ (List.mem_append_left _ (List.mem_map_of_mem hl))
    intro L hl
    rcases List.mem_append.mp hl with h | h
    · obtain ⟨J, hj, rfl⟩ := List.mem_map.mp h
      rw [← eq]
      exact nestedPull s one pos (t.effectiveCanonical J hj).1
        ((pairing_comm _ _ _).trans (prev J hj)) (ih pos prev J hj)
    rw [List.mem_singleton.mp h]
    exact newPrime s eff

/-- For an earlier centre L, test both L and the residual cycle F-L against a later J. -/
theorem nestedPairs {F : SchemeWeilDivisor A.X}
    (orth : ∀ L ∈ t.transforms, A.regular.pairing L F = 0) :
    t.transforms.Pairwise (fun L J ↦ Nested L J ∧ (L ≤ F → Nested (F - L) J)) := by
  induction t with
  | base => simp [transforms]
  | @step X Y Z s one t ih =>
    rw [transforms] at orth ⊢
    have eq : pull s (s.data.push F) = F := by
      rw [decompose s one, row, orth _ (by simp), zero_smul, add_zero]
    have prev (L) (hl : L ∈ t.transforms) : Y.regular.pairing L (s.data.push F) = 0 := by
      rw [← pair s, eq]
      exact orth _ (List.mem_append_left _ (List.mem_map_of_mem hl))
    rw [List.pairwise_append, List.pairwise_map]
    refine ⟨?_, by simp, ?_⟩
    · apply List.pairwise_of_forall_sublist
      intro L J sub
      have hl := sub.subset (show L ∈ [L, J] by simp)
      have hj := sub.subset (show J ∈ [L, J] by simp)
      have z := (List.pairwise_cons.mp (t.orthogonalPairs.sublist sub)).1 J (by simp)
      obtain ⟨a, b⟩ := (List.pairwise_cons.mp ((ih prev).sublist sub)).1 J (by simp)
      have ej := (t.effectiveCanonical J hj).1
      refine ⟨nestedPull s one (t.effectiveCanonical L hl).1 ej z a, fun le ↦ ?_⟩
      have down : L ≤ s.data.push F := by
        intro i
        rw [← strictCoeff s L i]
        exact le _
      have zz : Y.regular.pairing (s.data.push F - L) J = 0 := by
        rw [map_sub, LinearMap.sub_apply, pairing_comm, prev J hj, z, sub_zero]
      have h := nestedPull s one (sub_nonneg.mpr down) ej zz (b down)
      rwa [pull_sub, eq] at h
    · intro L hl J hj
      obtain ⟨D, hd, rfl⟩ := List.mem_map.mp hl
      rw [List.mem_singleton.mp hj]
      exact ⟨newPrime s (effective s (t.effectiveCanonical D hd).1),
        fun le ↦ newPrime s (sub_nonneg.mpr le)⟩

/-- On an effective cycle of negative canonical degree at least one component
has negative canonical degree. Here G is the only possible such component. -/
private theorem containsG {F D : SchemeWeilDivisor A.X} {G : CodimensionOnePoint A.X}
    (pos : 0 ≤ D) (le : D ≤ F) (neg : A.regular.pairing D A.K < 0)
    (others : ∀ i ∈ F.support, i ≠ G → 0 ≤ row A.regular i A.K) : D G ≠ 0 := by
  intro zero
  apply neg.not_ge
  rw [expand_left]
  refine Finset.sum_nonneg fun i hi ↦ mul_nonneg (pos i) (others i ?_ ?_)
  · have l : D i ≤ F i := le i
    have p : 0 ≤ D i := pos i
    have := Finsupp.mem_support_iff.mp hi
    exact Finsupp.mem_support_iff.mpr (by omega)
  · rintro rfl
    exact Finsupp.mem_support_iff.mp hi zero

/-- In fact every ordered pair over the fibre satisfies both inequalities. -/
theorem proximity {F : SchemeWeilDivisor A.X} {G : CodimensionOnePoint A.X}
    (orth : ∀ L ∈ t.transforms, A.regular.pairing L F = 0)
    (can : A.regular.pairing F A.K = -2)
    (others : ∀ i ∈ F.support, i ≠ G → 0 ≤ row A.regular i A.K)
    {ls : List (SchemeWeilDivisor A.X)} (sub : ls.Sublist t.transforms)
    (over : ∀ L ∈ ls, L ≤ F) : ls.Pairwise (fun L J ↦ J ≤ L ∧ L + J ≤ F) := by
  apply List.pairwise_of_forall_sublist
  intro L J h
  have hl := h.subset (show L ∈ [L, J] by simp)
  have hj := h.subset (show J ∈ [L, J] by simp)
  obtain ⟨a, b⟩ := (List.pairwise_cons.mp ((t.nestedPairs orth).sublist (h.trans sub))).1
    J (by simp)
  obtain ⟨pl, kl⟩ := t.effectiveCanonical L (sub.subset hl)
  obtain ⟨pj, kj⟩ := t.effectiveCanonical J (sub.subset hj)
  have gl := containsG pl (over L hl) (by rw [kl]; decide) others
  have gj := containsG pj (over J hj) (by rw [kj]; decide) others
  have gr := containsG (sub_nonneg.mpr (over L hl)) (sub_le_self F pl)
    (by rw [map_sub, LinearMap.sub_apply, can, kl]; decide) others
  exact ⟨a.le G gl gj, by rw [add_comm]; exact le_sub_iff_add_le.mp ((b (over L hl)).le G gr gj)⟩

open scoped Classical in
/-- Retain the original chronological order within each fibre. -/
@[expose] def above (F : SchemeWeilDivisor A.X) :=
  t.transforms.filter fun L ↦ decide (L ≤ F)

theorem mem_above {L F : SchemeWeilDivisor A.X} :
    L ∈ t.above F ↔ L ∈ t.transforms ∧ L ≤ F := by
  simp [above]

private theorem above_step (s : Model.Step A B) (one : weight k s.data.e = 1)
    {C : Model k} (u : PointSequence B C) (D : SchemeWeilDivisor B.X) (eff : 0 ≤ D) :
    (step s one u).above (pull s D) = (u.above D).map (pull s) ++
      (if pull s D s.data.e = 0 then [] else [Transform.exceptional s]) := by
  classical
  have test (L) : pull s L ≤ pull s D ↔ L ≤ D := by
    refine ⟨fun h i ↦ ?_, fun le ↦ Transform.monotone s le⟩
    rw [← strictCoeff s L i, ← strictCoeff s D i]
    exact h _
  have ht : Transform.exceptional s ≤ pull s D ↔ pull s D s.data.e ≠ 0 := by
    constructor
    · intro le
      have h : (1 : ℤ) ≤ pull s D s.data.e := by
        simpa [Transform.exceptional] using le s.data.e
      omega
    · intro ne
      exact (newPrime s (D := pull s D) (effective s eff)).le _ ne (by simp [Transform.exceptional])
  unfold above
  rw [transforms, List.filter_append, List.filter_map]
  simp only [Function.comp_def, test, List.filter_cons, List.filter_nil, ht, decide_eq_true_eq,
    ne_eq, ite_not]

/-- At one centre, the multiplicity is zero off the fibre, or the contribution of
one smooth branch or two distinct transverse branches on the preceding model. -/
def LocalCrossing (s : Model.Step A B) (D : SchemeWeilDivisor B.X) : Prop :=
  let m := pull s D s.data.e
  m = 0 ∨ (∃ i ∈ D.support, m = D i) ∨
    ∃ i ∈ D.support, ∃ j ∈ D.support, i ≠ j ∧ m = D i + D j

/-- Compute the new multiplicity by intersecting the strict part with the exceptional
curve. This formula does not require normal crossings. -/
theorem multiplicity (s : Model.Step A B) (one : weight k s.data.e = 1)
    (D : SchemeWeilDivisor B.X) :
    pull s D s.data.e = ∑ j ∈ D.support, D j * A.regular.entry s.data.e (s.data.strict j) := by
  let T : SchemeWeilDivisor A.X :=
    ∑ j ∈ D.support, Finsupp.single (s.data.strict j) (D j)
  have pushT : s.data.push T = D := by
    simp only [T, map_sum, s.data.keep]
    exact Finsupp.sum_single D
  have miss : T s.data.e = 0 := by
    simp only [T, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne (s.data.separate j).symm
  have id := decompose s one T
  rw [pushT] at id
  rw [id, Finsupp.add_apply, miss, zero_add, Finsupp.smul_apply, smul_eq_mul,
    Transform.exceptional, Finsupp.single_eq_same, mul_one, row]
  simp only [T, map_sum, pairing_single, one_mul]

/-- Only strict branches intersecting the exceptional curve contribute. At a simple
normal crossing at most two branches meet it, each with intersection number one. -/
@[expose] def Transverse (s : Model.Step A B) (D : SchemeWeilDivisor B.X) : Prop :=
  ∃ J : Finset (CodimensionOnePoint B.X), J ⊆ D.support ∧ J.card ≤ 2 ∧
    (∀ i ∈ J, A.regular.entry s.data.e (s.data.strict i) = 1) ∧
    ∀ i ∈ D.support, i ∉ J → A.regular.entry s.data.e (s.data.strict i) = 0

theorem crossing (s : Model.Step A B) (one : weight k s.data.e = 1)
    {D : SchemeWeilDivisor B.X} (tr : Transverse s D) : LocalCrossing s D := by
  classical
  obtain ⟨J, sub, count, unit, zero⟩ := tr
  have sum : pull s D s.data.e = ∑ j ∈ J, D j := by
    rw [multiplicity s one, ← Finset.sum_subset sub
      (f := fun j ↦ D j * A.regular.entry s.data.e (s.data.strict j))
      (fun i hi no ↦ by rw [zero i hi no, mul_zero])]
    exact Finset.sum_congr rfl (fun i hi ↦ by rw [unit i hi, mul_one])
  unfold LocalCrossing
  rw [sum]
  rcases show J.card = 0 ∨ J.card = 1 ∨ J.card = 2 by omega with h | h | h
  · left
    rw [Finset.card_eq_zero.mp h, Finset.sum_empty]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    exact .inr (.inl ⟨i, sub (by simp), Finset.sum_singleton _ _⟩)
  · obtain ⟨i, j, ne, rfl⟩ := Finset.card_eq_two.mp h
    exact .inr (.inr ⟨i, sub (by simp), j, sub (by simp), ne, Finset.sum_pair ne⟩)

/-- Start with a reduced prime fibre. Only the local multiplicity rule is supplied. -/
inductive FibreTrace : {X Y : Model k} → PointSequence X Y → SchemeWeilDivisor X.X → Prop
  | base (X : Model k) (i : CodimensionOnePoint X.X) :
      FibreTrace (.base X) (Finsupp.single i 1)
  | step {X Y Z : Model k} {u : PointSequence Y Z} {D : SchemeWeilDivisor Y.X}
      (s : Model.Step X Y) (one : weight k s.data.e = 1)
      (rest : FibreTrace u D) (localRule : LocalCrossing s D) :
      FibreTrace (.step s one u) (pull s D)

/-- Test the actual pushforwards of the fibre, ending at a single reduced prime. -/
@[expose] def SimpleFibre : {X Y : Model k} → PointSequence X Y → SchemeWeilDivisor X.X → Prop
  | _, _, .base _, D => ∃ i, D = Finsupp.single i 1
  | _, _, .step s _ u, D => Transverse s (s.data.push D) ∧ u.SimpleFibre (s.data.push D)

/-- Orthogonality recovers the exact total transforms at all intermediate stages. -/
theorem traceOfSimple {F : SchemeWeilDivisor A.X} (simple : t.SimpleFibre F)
    (orth : ∀ L ∈ t.transforms, A.regular.pairing L F = 0) : FibreTrace t F := by
  induction t with
  | base X =>
    rw [SimpleFibre] at simple
    obtain ⟨i, rfl⟩ := simple
    exact .base X i
  | @step X Y Z s one u ih =>
    rw [SimpleFibre] at simple
    rw [transforms] at orth
    have eq : pull s (s.data.push F) = F := by
      rw [decompose s one, row, orth _ (by simp), zero_smul, add_zero]
    have prev (L) (hl : L ∈ u.transforms) : Y.regular.pairing L (s.data.push F) = 0 := by
      rw [← pair s, eq]
      exact orth _ (List.mem_append_left _ (List.mem_map_of_mem hl))
    exact eq ▸ FibreTrace.step s one (ih simple.2 prev) (crossing s one simple.1)

private theorem ordered {α : Type*} {i j : α} {xs : List α}
    (hi : i ∈ xs) (hj : j ∈ xs) (ne : i ≠ j) :
    [i,j].Sublist xs ∨ [j,i].Sublist xs := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    rcases List.mem_cons.mp hi with eq | a
    · subst x
      exact .inl (List.cons_sublist_cons.mpr
        (List.singleton_sublist.mpr ((List.mem_cons.mp hj).resolve_left ne.symm)))
    rcases List.mem_cons.mp hj with eq | b
    · subst x
      exact .inr (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr a))
    exact (ih a b).imp (fun h ↦ h.cons _) (fun h ↦ h.cons _)

private theorem offCanonical (s : Model.Step A B) {D : SchemeWeilDivisor B.X}
    (eff : 0 ≤ D) (off : pull s D s.data.e = 0) (i) (hi : D i ≠ 0) :
    row A.regular (s.data.strict i) A.K = row B.regular i B.K := by
  classical
  have low : Finsupp.single i 1 ≤ D := by
    intro j
    have p : 0 ≤ D j := eff j
    simp only [Finsupp.single_apply]
    split <;> grind
  have eq : pull s (Finsupp.single i 1) = Finsupp.single (s.data.strict i) 1 := by
    apply Finsupp.ext; intro j
    rcases s.data.cover j with rfl | ⟨l, rfl⟩
    · have h := Transform.monotone s low s.data.e
      have z := effective s (D := Finsupp.single i 1) (fun j ↦ by
        simp only [Finsupp.single_apply]; split <;> decide) s.data.e
      rw [Finsupp.single_eq_of_ne (s.data.separate i).symm]
      omega
    · rw [strictCoeff]
      simp [Finsupp.single_apply]
  rw [row, ← eq, Transform.canonical]

private theorem appendCrossing (s : Model.Step A B) {D : SchemeWeilDivisor B.X}
    (eff : 0 ≤ D) (rule : LocalCrossing s D) (hit : pull s D s.data.e ≠ 0)
    (cs : List (CodimensionOnePoint B.X)) (mem : ∀ i, i ∈ cs ↔ D i ≠ 0)
    (c : Crossings (cs.map fun i ↦ (D i).toNat)) :
    Crossings ((pull s D s.data.e).toNat :: cs.map fun i ↦ (D i).toNat) := by
  rcases rule with h | ⟨i, hi, h⟩ | ⟨i, hi, j, hj, ne, h⟩
  · exact (hit h).elim
  · rw [h]
    exact .single c (List.mem_map_of_mem ((mem i).mpr (Finsupp.mem_support_iff.mp hi)))
  · have a := (mem i).mpr (Finsupp.mem_support_iff.mp hi)
    have b := (mem j).mpr (Finsupp.mem_support_iff.mp hj)
    rw [h, Int.toNat_add (show 0 ≤ D i from eff i) (show 0 ≤ D j from eff j)]
    rcases ordered a b ne with sub | sub
    · exact .double c (sub.map fun l ↦ (D l).toNat)
    · rw [add_comm]
      exact .double c (sub.map fun l ↦ (D l).toNat)

variable {t} {F : SchemeWeilDivisor A.X}

/-- List components newest first. The head is the last exceptional curve whenever
at least one centre belongs to this fibre. Off-fibre steps preserve its degree. -/
theorem FibreTrace.components (trace : FibreTrace t F) :
    0 ≤ F ∧ ∃ (i : CodimensionOnePoint A.X) (cs : List (CodimensionOnePoint A.X)),
      (∀ j, j ∈ i :: cs ↔ F j ≠ 0) ∧
      Crossings ((i :: cs).map fun j ↦ (F j).toNat) ∧
      cs.length = (t.above F).length ∧
      (cs ≠ [] → row A.regular i A.K = -1) := by
  classical
  induction trace with
  | base X i =>
    refine ⟨?_, i, [], ?_, ?_, ?_, by simp⟩
    · intro j
      change 0 ≤ Finsupp.single i (1 : ℤ) j
      simp only [Finsupp.single_apply]
      split <;> decide
    · intro j
      simp [Finsupp.single_apply, eq_comm]
    · simpa using Crossings.start
    · simp [above, transforms]
  | @step X Y Z u D s one _ rule ih =>
    obtain ⟨eff, i, cs, mem, hist, len, last⟩ := ih
    have pos : 0 ≤ pull s D := effective s eff
    have strict (j) : s.data.strict j ∈ (i :: cs).map s.data.strict ↔
        pull s D (s.data.strict j) ≠ 0 := by
      rw [strictCoeff, ← mem]
      simp
    have miss : s.data.e ∉ (i :: cs).map s.data.strict := by
      simp only [List.mem_map, not_exists, not_and]
      exact fun j _ ↦ s.data.separate j
    have mapEq : ((i :: cs).map s.data.strict).map (fun j ↦ (pull s D j).toNat) =
        (i :: cs).map fun j ↦ (D j).toNat := by
      simp only [List.map_map, Function.comp_def, strictCoeff]
    rw [above_step s one u D eff]
    by_cases off : pull s D s.data.e = 0
    · rw [ite_eq_left off]
      refine ⟨pos, s.data.strict i, cs.map s.data.strict, ?_, mapEq.symm ▸ hist, ?_, ?_⟩
      · intro j
        change j ∈ (i :: cs).map s.data.strict ↔ _
        rcases s.data.cover j with rfl | ⟨l, rfl⟩
        · exact iff_of_false miss (not_not.mpr off)
        exact strict l
      · simp [len]
      · intro ne
        rw [offCanonical s eff off i ((mem i).mp (by simp))]
        exact last (by rintro rfl; simp at ne)
    · rw [ite_eq_right off]
      refine ⟨pos, s.data.e, (i :: cs).map s.data.strict, ?_, ?_, ?_,
        fun _ ↦ exceptionalCanonical s one⟩
      · intro j
        rcases s.data.cover j with rfl | ⟨l, rfl⟩
        · simp [off]
        rw [List.mem_cons, or_iff_right (s.data.separate l), strict]
      · rw [List.map_cons, mapEq]
        exact appendCrossing s eff rule off _ mem hist
      · simp [len]

/-- One negative component forces all transforms through it, and forces at least
two centres. The original fibre still contributes a component after the first step. -/
theorem incidence (trace : FibreTrace t F) (nonempty : t.above F ≠ [])
    (orth : ∀ L ∈ t.transforms, A.regular.pairing L F = 0)
    (can : A.regular.pairing F A.K = -2) {G : CodimensionOnePoint A.X}
    {H : SchemeWeilDivisor A.X}
    (others : ∀ i ∈ F.support, i ≠ G → row A.regular i H = 0 ∧ 0 ≤ row A.regular i A.K) :
    Incidence A H ⟨F, G, t.above F⟩ := by
  obtain ⟨pos, i, cs, mem, hist, len, last⟩ := trace.components
  have ne : cs ≠ [] := by
    intro h
    rw [h, List.length_nil] at len
    exact nonempty (List.length_eq_zero_iff.mp len.symm)
  have hi := last ne
  have ig : i = G := by
    by_contra diff
    have := (others i (Finsupp.mem_support_iff.mpr ((mem i).mp (by simp))) diff).2
    omega
  subst i
  have low : 2 ≤ F G := by
    classical
    rw [expand_left, ← Finset.add_sum_erase _ _
      (Finsupp.mem_support_iff.mpr ((mem G).mp (by simp))), hi] at can
    have h : 0 ≤ ∑ i ∈ F.support.erase G, F i * row A.regular i A.K :=
      Finset.sum_nonneg fun i h ↦ mul_nonneg (pos i)
        (others i (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1).2
    omega
  rw [List.map_cons] at hist
  have lb := hist.centres (by omega)
  rw [List.length_map, len] at lb
  have pairs := t.proximity orth can (fun j hj diff ↦ (others j hj diff).2)
    (ls := t.above F) List.filter_sublist (fun _ h ↦ (t.mem_above.mp h).2)
  refine ⟨pos, hi, others, ⟨_, hist, by rw [List.length_map, len]⟩,
    (pairs.imp (fun h ↦ h.1)).isChain, ?_⟩
  change ∃ L J ls, t.above F = L :: J :: ls ∧ _
  cases h : t.above F with
  | nil => contradiction
  | cons L ls =>
    cases ls with
    | nil => simp [h] at lb; omega
    | cons J rest =>
      rw [h] at pairs
      exact ⟨L, J, rest, rfl, ((List.pairwise_cons.mp pairs).1 J (by simp)).2⟩

variable {R : RuledModel A.regular} {S P : SchemeWeilDivisor B.X}

/-- Remaining local geometry. The fibre downstairs is reduced, the centres obey
the crossing rule, and all components except one are contracted with nonnegative
canonical degree. No ordering or inequalities on total transforms are assumed. -/
@[expose] def LocalFibres (t : PointSequence A B) (R : RuledModel A.regular) : Prop :=
  ∀ b : R.ruling.B, IsClosed {b} → ∀ D : SchemeWeilDivisor A.X,
    R.IsFibre D → 0 ≤ D → (∀ i : CodimensionOnePoint A.X, i ∈ D.support ↔ R.ruling.g i = b) →
    t.above D ≠ [] → t.SimpleFibre D ∧
      ∃ G : CodimensionOnePoint A.X, ∀ i ∈ D.support, i ≠ G →
        row A.regular i R.H = 0 ∧ 0 ≤ row A.regular i A.K

theorem closedCycle [IsAlgClosed k] {b : R.ruling.B} (cl : IsClosed {b}) :
    ∃ D : SchemeWeilDivisor A.X, R.IsFibre D ∧ 0 ≤ D ∧
      ∀ i : CodimensionOnePoint A.X, i ∈ D.support ↔ R.ruling.g i = b := by
  obtain ⟨D, M, rep, deg, eff, supp, _, _⟩ :=
    closed_fiber A.regular cl (R.ruling.connected b cl)
  refine ⟨D, ⟨M, rep, ?_⟩, eff, supp⟩
  have nz := (R.ruling.B ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed cl
  rw [Scheme.Hom.residueDegree_eq_finrank, ← Scheme.residueFieldBaseAlgebra_eq_compHom k] at nz deg
  have := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero nz)
  rw [deg, Module.finrank_of_bijective_algebraMap
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)), Nat.cast_one]

/-- Assign a base point by any prime component. The containment test below proves
that all choices give the same point. -/
def point (R : RuledModel A.regular) (L : SchemeWeilDivisor A.X) : R.ruling.B := by
  classical
  exact if h : L.support.Nonempty then R.ruling.g (h.choose : A.X)
    else genericPoint R.ruling.B

private theorem component (R : RuledModel A.regular) {L} (hl : L ∈ t.transforms) :
    ∃ i ∈ L.support, R.ruling.g (i : A.X) = point R L := by
  have ne : L ≠ 0 := by
    intro e
    have := t.squares L hl
    simp [e] at this
  have h := Finsupp.support_nonempty_iff.mpr ne
  exact ⟨h.choose, h.choose_spec, by rw [point, dite_eq_left h]⟩

variable (g : BaseInputs t R S P)
include g

private theorem verticalDegree {L} (hl : L ∈ t.transforms) : fiberDegree R.ruling.g L = 0 := by
  rw [← R.fibrePair g.fibre, pairing_comm, g.fibrePull]
  exact t.vertical _ _ hl

private theorem pointClosed {L} (hl : L ∈ t.transforms) : IsClosed {point R L} := by
  obtain ⟨i, hi, eq⟩ := component R hl
  rw [← eq]
  exact closed_of_fiberDegree_zero A.regular R.ruling.base R.ruling.ample
    (t.effectiveCanonical L hl).1 (verticalDegree g hl) hi

theorem cycleOrth {D} (fib : R.IsFibre D) :
    ∀ L ∈ t.transforms, A.regular.pairing L D = 0 := by
  intro L hl
  rw [pairing_comm, R.fibrePair fib, verticalDegree g hl]

theorem over_iff {b : R.ruling.B} {D : SchemeWeilDivisor A.X} (fib : R.IsFibre D)
    (eff : 0 ≤ D) (supp : ∀ i : CodimensionOnePoint A.X, i ∈ D.support ↔ R.ruling.g i = b)
    {L} (hl : L ∈ t.transforms) : L ≤ D ↔ point R L = b := by
  obtain ⟨i, hi, eq⟩ := component R hl
  have ne := Finsupp.mem_support_iff.mp hi
  rw [← eq, ← supp, Finsupp.mem_support_iff]
  constructor
  · intro le
    have a := (t.effectiveCanonical L hl).1 i
    have d : L i ≤ D i := le i
    omega
  · intro nz
    exact (t.nestedFibre eff (cycleOrth g fib) L hl).le i nz ne

open scoped Classical in
private theorem block [IsAlgClosed k] (loc : LocalFibres t R) {b : R.ruling.B}
    (hb : b ∈ t.transforms.map (point R)) :
    ∃ f : FibreCycles A.X, R.IsFibre f.cycle ∧ Incidence A R.H f ∧
      f.transforms = t.transforms.filter (fun L ↦ decide (point R L = b)) ∧
      (∀ i : CodimensionOnePoint A.X, i ∈ f.cycle.support ↔ R.ruling.g i = b) := by
  classical
  obtain ⟨L, hl, rfl⟩ := List.mem_map.mp hb
  have cl := pointClosed g hl
  obtain ⟨D, fib, eff, supp⟩ := closedCycle cl
  have ne : t.above D ≠ [] := List.ne_nil_of_mem
    (t.mem_above.mpr ⟨hl, (over_iff g fib eff supp hl).mpr rfl⟩)
  obtain ⟨trace, G, others⟩ := loc _ cl D fib eff supp ne
  have can : A.regular.pairing D A.K = -2 := by
    rw [← g.canonical, R.fibrePair fib]
    exact R.ruling.degree (by rw [g.canonical]; exact A.serre)
  refine ⟨⟨D, G, t.above D⟩, fib, incidence (t.traceOfSimple trace (cycleOrth g fib)) ne
    (cycleOrth g fib) can others, ?_, supp⟩
  apply List.filter_congr
  intro J hj
  simp only [over_iff g fib eff supp hj]

omit g in
private theorem partition {α β : Type*} [DecidableEq β] (ls : List α) (nd : ls.Nodup)
    (label : α → β) :
    ((ls.map label).dedup.flatMap fun b ↦ ls.filter (fun x ↦ decide (label x = b))).Perm ls := by
  have nodup := List.nodup_dedup (ls.map label)
  apply (List.perm_ext_iff_of_nodup _ nd).mpr
  · intro x
    simp only [List.mem_flatMap, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨_, List.mem_map_of_mem hx, hx, rfl⟩⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ ↦ nd.filter _, nodup.imp ?_⟩
    intro a b ne x ha hb
    exact ne ((of_decide_eq_true (List.mem_filter.mp ha).2).symm.trans
      (of_decide_eq_true (List.mem_filter.mp hb).2))

/-- Replace only the fibre enumeration, leaving the ruling and the divisors fixed. -/
@[expose] def regroup (R : RuledModel A.regular) (fs : List (FibreCycles A.X)) :
    RuledModel A.regular := { R with fibres := fs }

open scoped Classical in
/-- The blocks are indexed by distinct occupied points. Each cycle has precisely the
support over its label, and filtering preserves the chronological order of its centres. -/
@[expose] def Grouped (t : PointSequence A B) (R : RuledModel A.regular)
    (fs : List (FibreCycles A.X)) : Prop :=
  let keys := (t.transforms.map (point R)).dedup
  ∃ f : {b // b ∈ keys} → FibreCycles A.X, fs = keys.attach.map f ∧
    ∀ b, (f b).transforms = t.transforms.filter (fun L ↦ decide (point R L = b.val)) ∧
      (∀ i : CodimensionOnePoint A.X, i ∈ (f b).cycle.support ↔ R.ruling.g i = b.val)

/-- Group the chronological list by its occupied closed points. The proof gives both
a permutation of the original list and the incidence conditions in every block. -/
theorem groupFibres [IsAlgClosed k] (loc : LocalFibres t R) :
    ∃ fs, TowerInputs t (regroup R fs) S P ∧ t.Grouped R fs := by
  classical
  let keys := (t.transforms.map (point R)).dedup
  have choose (b : {b // b ∈ keys}) := block g loc (List.mem_dedup.mp b.property)
  choose f spec using choose
  refine ⟨keys.attach.map f, ?_, f, rfl, fun b ↦ (spec b).2.2⟩
  have base : BaseInputs t (regroup R (keys.attach.map f)) S P :=
    ⟨g.canonical, g.sectionPull, g.fibrePull, g.baseSpan, g.baseAdjunction,
      g.nef, g.big, g.anticanonical, g.horizontal, g.negative, g.orthogonal, g.fibre,
      g.sectionDegree, g.fibreVertical⟩
  refine ⟨base, ?_, ?_, ?_⟩
  · change ((keys.attach.map f).flatMap FibreCycles.transforms).Perm t.transforms
    rw [List.flatMap_map]
    have eq : (fun b ↦ (f b).transforms) = fun b ↦
        t.transforms.filter (fun L ↦ decide (point R L = b.val)) :=
      funext fun b ↦ (spec b).2.2.1
    rw [eq, ← List.flatMap_map Subtype.val (fun b ↦
      t.transforms.filter (fun L ↦ decide (point R L = b))), List.attach_map_subtype_val]
    exact partition _ t.distinct _
  · intro c hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
    exact (spec b).1
  · intro c hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
    exact (spec b).2.1

/-- The grouped model has the same divisors and base morphism as the original. -/
def assembled [IsAlgClosed k] (g : BaseInputs t R S P) (loc : LocalFibres t R) :
    RuledModel A.regular := regroup R (groupFibres g loc).choose

theorem assembled_spec [IsAlgClosed k] (loc : LocalFibres t R) :
    TowerInputs t (assembled g loc) S P ∧ t.Grouped R (assembled g loc).fibres :=
  (groupFibres g loc).choose_spec

/-- Proposition 7.5 after constructing the blocks. Only the lattice and cover
calculations refer to the resulting enumeration of the fibres. -/
theorem excludedOfLocal [IsAlgClosed k] (loc : LocalFibres t R) (rank : R.RankOne)
    (cases : Alternatives R.data) {n : ℕ} (lattice : (assembled g loc).Lattice n)
    (cover : (assembled g loc).CoverGeometry) : False := by
  apply excluded (assembled_spec g loc).1 _ lattice _ cover
  · exact ⟨rank.prime, rank.large, rank.hDvd, rank.mDvd, rank.slope⟩
  · exact cases

end PointSequence
end Surfaces.Geonormal
