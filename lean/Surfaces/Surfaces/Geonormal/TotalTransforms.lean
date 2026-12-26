/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.RulingGeometry
public import Surfaces.Eff.BlowdownTest
public import Surfaces.Eff.BlowdownStep
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-! # Total transforms in the ruling of Geonormal, Proposition 7.5

We work with the project’s contractions of regular surface models. Read in reverse,
a step introduces one exceptional prime. The weight-one condition is needed for the
integral diagonal entries -1. All divisors on earlier models are pulled back through
every subsequent step.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal

universe u
variable {k : Type u} [Field k] {A B C : Model k}

namespace Transform

variable (s : Model.Step A B)

/-- The total transform has the prescribed line class and strict coefficients. -/
def pull (D : SchemeWeilDivisor B.X) : SchemeWeilDivisor A.X :=
  (s.data.lift D).choose

theorem line (D : SchemeWeilDivisor B.X) :
    A.regular.line (pull s D) = pullback s.f (B.regular.line D) :=
  (s.data.lift D).choose_spec.1

theorem push (D : SchemeWeilDivisor B.X) : s.data.push (pull s D) = D :=
  (s.data.lift D).choose_spec.2

abbrev exceptional := Finsupp.single s.data.e (1 : ℤ)

theorem orthogonal (D : SchemeWeilDivisor B.X) :
    A.regular.pairing (exceptional s) (pull s D) = 0 :=
  s.data.contracted.zero (line s D)

theorem pair (D E : SchemeWeilDivisor B.X) :
    A.regular.pairing (pull s D) (pull s E) = B.regular.pairing D E := by
  rw [s.data.projection _ (line s E), push]

theorem canonical (D : SchemeWeilDivisor B.X) :
    A.regular.pairing (pull s D) A.K = B.regular.pairing D B.K := by
  rw [A.regular.pairing_comm, discrepancy_degree s, push, row, orthogonal,
    add_zero, B.regular.pairing_comm]

theorem square (one : weight k s.data.e = 1) :
    A.regular.pairing (exceptional s) (exceptional s) = -1 := by
  rw [exceptional, pairing_single, exceptional_self A.regular _ s.data.first, one]
  norm_num

theorem exceptionalCanonical (one : weight k s.data.e = 1) :
    A.regular.pairing (exceptional s) A.K = -1 := by
  rw [A.regular.pairing_comm, discrepancy_degree s, exceptional, s.data.erase, map_zero,
    zero_add, row]
  exact square s one

theorem effective {D : SchemeWeilDivisor B.X} (hd : ∀ i, 0 ≤ D i) :
    ∀ i, 0 ≤ pull s D i := by
  have strict (j) : pull s D (s.data.strict j) = D j := DFunLike.congr_fun (push s D) j
  intro i
  rcases s.data.cover i with rfl | ⟨j, rfl⟩
  · let E := Finsupp.single s.data.e (pull s D s.data.e)
    have pos : ∀ j, 0 ≤ (pull s D - E) j := by
      intro j
      rw [Finsupp.sub_apply]
      rcases s.data.cover j with rfl | ⟨t, rfl⟩
      · simp [E]
      rw [strict, show E (s.data.strict t) = 0 from Finsupp.single_eq_of_ne
        (s.data.separate t), sub_zero]
      exact hd t
    have bound := away_nonneg A.regular pos (i := s.data.e) (by simp [E])
    rw [map_sub, row, orthogonal, pairing_single, one_mul,
      exceptional_self A.regular _ s.data.first] at bound
    by_contra! neg
    have := mul_pos_of_neg_of_neg neg (neg_neg_of_pos (A.regular.weight_positive s.data.e))
    omega
  · rw [strict]
    exact hd j

theorem pull_sub (D E : SchemeWeilDivisor B.X) :
    pull s (D - E) = pull s D - pull s E := by
  apply equal_of_push s
  · rw [map_sub, push, push, push]
  · rw [map_sub, row, orthogonal, orthogonal, orthogonal, sub_zero]

theorem monotone : Monotone (pull s) := by
  intro D E le
  have nonneg := effective s (D := E - D) (fun i ↦ sub_nonneg.mpr (le i))
  rw [pull_sub] at nonneg
  exact fun i ↦ sub_nonneg.mp (nonneg i)

/-- Orthogonality fixes the exceptional correction uniquely, even for signed divisors. -/
theorem decompose (one : weight k s.data.e = 1) (D : SchemeWeilDivisor A.X) :
    pull s (s.data.push D) = D + row A.regular s.data.e D • exceptional s := by
  apply equal_of_push s
  · rw [push, map_add, map_smul, exceptional, s.data.erase, smul_zero, add_zero]
  · unfold row
    rw [orthogonal, map_add, map_smul, smul_eq_mul, square s one]
    ring

theorem correction (one : weight k s.data.e = 1) (D E : SchemeWeilDivisor A.X) :
    A.regular.pairing D E + A.regular.pairing (exceptional s) D *
      A.regular.pairing (exceptional s) E = B.regular.pairing (s.data.push D) (s.data.push E) := by
  rw [B.regular.pairing_comm, ← s.data.projection _ (line s (s.data.push D)),
    decompose s one, map_add, map_smul, smul_eq_mul, A.regular.pairing_comm E D,
    A.regular.pairing_comm E, row]

end Transform

/-- A finite sequence of contractions to regular points with weight-one exceptional
curves. The source A is the final blown-up surface and B is the original model. -/
inductive PointSequence : Model k → Model k → Type (u + 1)
  | base (A : Model k) : PointSequence A A
  | step {A B C : Model k} (s : Model.Step A B) (one : weight k s.data.e = 1)
      (earlier : PointSequence B C) : PointSequence A C

namespace PointSequence

open Transform

/-- A chosen negative prime of square -1 starts such a sequence via Castelnuovo. -/
theorem start {i : CodimensionOnePoint A.X} (existsK : CanonicalExists k)
    (res : CanonicalRestriction k) (can : CanonicalModel A)
    (sq : A.regular.entry i i = -1) (neg : row A.regular i A.K < 0) :
    ∃ (B : Model k) (s : Model.Step A B), CanonicalModel B ∧ s.data.e = i ∧
      weight k s.data.e = 1 := by
  obtain ⟨B, s, cb, _, _, eq⟩ := contraction_step_at existsK res can (by omega) neg
  have h := exceptional_self A.regular _ s.data.first
  rw [← eq] at sq
  exact ⟨B, s, cb, eq, by omega⟩

open Scheme.Modules in
/-- In the geometric setting the residue weight is automatic. -/
theorem weightOne [IsAlgClosed k] (A : Model k) (i : CodimensionOnePoint A.X) :
    weight k i = 1 := by
  let _ := curveOver k i
  have := A.regular.prime_curve i
  have := A.regular.proper
  have cl := (prime i).subscheme.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace k
  suffices Function.Surjective (baseRingToGlobalSections k (prime i).subscheme) by
    exact congrArg (Nat.cast : ℕ → ℤ)
      (finrank_cohomology_zero_trivial_eq_one_of_surjective k this)
  intro x
  obtain ⟨z, rfl⟩ := cl.2 x
  refine ⟨(Scheme.ΓSpecIso (.of k)).hom z, ?_⟩
  rw [baseRingToGlobalSections_apply]
  simp

/-- Any run of the existing surface program over an algebraically closed field
can be equipped with the ordered transforms below. -/
theorem ofReaches [IsAlgClosed k] (run : A.Reaches B) : Nonempty (PointSequence A B) := by
  induction run using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.base _⟩
  | head step _ ih =>
    obtain ⟨s⟩ := step
    obtain ⟨t⟩ := ih
    exact ⟨.step s (weightOne _ _) t⟩

@[expose] def total :
    {A B : Model k} → PointSequence A B → SchemeWeilDivisor B.X → SchemeWeilDivisor A.X
  | _, _, .base _, D => D
  | _, _, .step s _ t, D => pull s (t.total D)

@[expose] def down :
    {A B : Model k} → PointSequence A B → SchemeWeilDivisor A.X → SchemeWeilDivisor B.X
  | _, _, .base _, D => D
  | _, _, .step s _ t, D => t.down (s.data.push D)

/-- The oldest exceptional divisor appears first. -/
@[expose] def transforms :
    {A B : Model k} → PointSequence A B → List (SchemeWeilDivisor A.X)
  | _, _, .base _ => []
  | _, _, .step s _ t => t.transforms.map (pull s) ++ [exceptional s]

def morphism : {A B : Model k} → PointSequence A B → (A.X ⟶ B.X)
  | _, _, .base A => 𝟙 A.X
  | _, _, .step s _ t => s.f ≫ t.morphism

variable (t : PointSequence A B)

theorem modification : IsModification t.morphism := by
  induction t with
  | base => rw [morphism]; infer_instance
  | step s _ t ih =>
    have := s.modification
    rw [morphism]
    infer_instance

theorem totalLine (D : SchemeWeilDivisor B.X) :
    A.regular.line (t.total D) = pullback t.morphism (B.regular.line D) := by
  induction t with
  | base => rw [total, morphism, pullback_id]
  | step s _ t ih => rw [total, morphism, Transform.line, ih, pullback_comp]

theorem totalMonotone : Monotone t.total := by
  induction t with
  | base => exact fun _ _ h ↦ h
  | step s _ t ih => exact (Transform.monotone s).comp ih

theorem projection (D : SchemeWeilDivisor A.X) (E : SchemeWeilDivisor B.X) :
    A.regular.pairing D (t.total E) = B.regular.pairing (t.down D) E := by
  induction t with
  | base => rfl
  | step s _ t ih => rw [total, down, s.data.projection _ (line s _), ih]

theorem down_total (D : SchemeWeilDivisor B.X) : t.down (t.total D) = D := by
  induction t with
  | base => rfl
  | step s _ t ih => rw [total, down, push, ih]

theorem totalPair (D E : SchemeWeilDivisor B.X) :
    A.regular.pairing (t.total D) (t.total E) = B.regular.pairing D E := by
  rw [projection, down_total]

theorem effectiveCanonical :
    ∀ L ∈ t.transforms, (∀ i, 0 ≤ L i) ∧ A.regular.pairing L A.K = -1 := by
  induction t with
  | base => simp [transforms]
  | step s one t ih =>
    intro L hl
    rw [transforms, List.mem_append, List.mem_singleton] at hl
    rcases hl with h | rfl
    · obtain ⟨D, hd, rfl⟩ := List.mem_map.mp h
      exact ⟨effective s (ih D hd).1, (canonical s D).trans (ih D hd).2⟩
    · refine ⟨?_, exceptionalCanonical s one⟩
      intro i
      classical
      simp only [Transform.exceptional, Finsupp.single_apply]
      split <;> decide

theorem squares : ∀ L ∈ t.transforms, A.regular.pairing L L = -1 := by
  induction t with
  | base => simp [transforms]
  | step s one t ih =>
    intro L hl
    rw [transforms, List.mem_append, List.mem_singleton] at hl
    rcases hl with h | rfl
    · obtain ⟨D, hd, rfl⟩ := List.mem_map.mp h
      exact (pair s D D).trans (ih D hd)
    · exact square s one

theorem orthogonalPairs :
    t.transforms.Pairwise (fun L J ↦ A.regular.pairing L J = 0) := by
  induction t with
  | base => simp [transforms]
  | step s _ t ih =>
    rw [transforms, List.pairwise_append, List.pairwise_map]
    refine ⟨ih.imp (fun {D E} h ↦ (pair s D E).trans h), by simp, ?_⟩
    intro L hl J hj
    obtain ⟨D, _, rfl⟩ := List.mem_map.mp hl
    rw [List.mem_singleton.mp hj, pairing_comm, orthogonal]

theorem distinct : t.transforms.Nodup := by
  apply List.pairwise_of_forall_sublist
  intro L J sub eq
  subst J
  have h := t.orthogonalPairs.sublist sub
  have sq := t.squares L (sub.subset (by simp))
  simp [sq] at h

theorem disjoint (L) (hl : L ∈ t.transforms) (J) (hj : J ∈ t.transforms) (hne : L ≠ J) :
    A.regular.pairing L J = 0 := by
  have pairs := t.orthogonalPairs
  revert hl hj pairs
  generalize t.transforms = ls
  induction ls with
  | nil => simp
  | cons x xs ih =>
    intro hl hj p
    obtain ⟨hx, tail⟩ := List.pairwise_cons.mp p
    rcases List.mem_cons.mp hl with rfl | hl₂ <;> rcases List.mem_cons.mp hj with rfl | hj
    · contradiction
    · exact hx _ hj
    · rw [pairing_comm]
      exact hx _ hl₂
    · exact ih hl₂ hj tail

theorem vertical (D : SchemeWeilDivisor B.X) :
    ∀ L ∈ t.transforms, A.regular.pairing L (t.total D) = 0 := by
  induction t with
  | base => simp [transforms]
  | step s _ t ih =>
    intro L hl
    rw [transforms, List.mem_append, List.mem_singleton] at hl
    rw [total]
    rcases hl with h | rfl
    · obtain ⟨E, he, rfl⟩ := List.mem_map.mp h
      exact (pair s E _).trans (ih D E he)
    · exact orthogonal s _

/-- Full projection formula with the correction for each individual centre. -/
theorem pairing (D E : SchemeWeilDivisor A.X) :
    A.regular.pairing D E + (t.transforms.map fun L ↦
      A.regular.pairing L D * A.regular.pairing L E).sum =
      B.regular.pairing (t.down D) (t.down E) := by
  induction t with
  | base => simp [transforms, down]
  | @step X Y Z s one t ih =>
    simp only [transforms, down, List.map_append, List.map_map, Function.comp_def,
      List.map_singleton, List.sum_append, List.sum_singleton]
    have pr (L : SchemeWeilDivisor Y.X) (D : SchemeWeilDivisor X.X) :
        X.regular.pairing (pull s L) D = Y.regular.pairing L (s.data.push D) := by
      rw [pairing_comm, s.data.projection _ (line s _), pairing_comm]
    rw [← ih]
    simp_rw [pr]
    rw [add_comm _ (_ * _), ← add_assoc, correction s one]

theorem canonicalPair (D : SchemeWeilDivisor B.X) :
    A.regular.pairing (t.total D) A.K = B.regular.pairing D B.K := by
  induction t with
  | base => rfl
  | step s _ t ih => rw [total, canonical, ih]

/-- Only the expansion downstairs in the section and fibre is required. The exceptional
coefficients are recovered by the projection formula, in any grouping by fibres. -/
theorem expansion (H : SchemeWeilDivisor A.X) (S F : SchemeWeilDivisor B.X)
    (ls : List (SchemeWeilDivisor A.X)) (grouped : ls.Perm t.transforms)
    (span : ∃ x y : ℤ, ∀ D, B.regular.pairing (t.down H) D =
      B.regular.pairing (x • S + y • F) D) :
    ∃ (x y : ℤ) (z : SchemeWeilDivisor A.X → ℤ), ∀ D, A.regular.pairing H D =
      A.regular.pairing (x • t.total S + y • t.total F) D +
      (ls.map fun L ↦ z L * A.regular.pairing L D).sum := by
  obtain ⟨x, y, rep⟩ := span
  refine ⟨x, y, fun L ↦ -A.regular.pairing L H, fun D ↦ ?_⟩
  have h := t.pairing H D
  rw [rep, B.regular.pairing_comm, map_add, map_smul, map_smul,
    ← t.projection, ← t.projection] at h
  rw [A.regular.pairing_comm (_ + _) D, map_add, map_smul, map_smul,
    (grouped.map (fun L ↦ -A.regular.pairing L H * A.regular.pairing L D)).sum_eq]
  have aux (l : List (SchemeWeilDivisor A.X)) :
      (l.map fun L ↦ -A.regular.pairing L H * A.regular.pairing L D).sum =
      -(l.map fun L ↦ A.regular.pairing L H * A.regular.pairing L D).sum := by
    rw [List.sum_neg, List.map_map]
    simp only [Function.comp_def, neg_mul]
  rw [aux, ← h, add_neg_cancel_right]

/-- Local incidence on a reducible fibre. Consecutive transforms are nested, and the
second centre is on the strict transform of the original fibre. -/
structure Incidence (A : Model k) (H : SchemeWeilDivisor A.X) (f : FibreCycles A.X) : Prop where
  effective : ∀ i, 0 ≤ f.cycle i
  last : row A.regular f.G A.K = -1
  contracted : ∀ i ∈ f.cycle.support, i ≠ f.G → row A.regular i H = 0 ∧
    0 ≤ row A.regular i A.K
  history : ∃ xs, Crossings ((f.cycle f.G).toNat :: xs) ∧ xs.length = f.transforms.length
  adjacent : f.transforms.IsChain (· ≥ ·)
  initial : ∃ L J ls, f.transforms = L :: J :: ls ∧ L + J ≤ f.cycle

theorem fibreGeometry {f : FibreCycles A.X} {H : SchemeWeilDivisor A.X}
    (inc : Incidence A H f) (sub : ∀ L ∈ f.transforms, L ∈ t.transforms) :
    FibreGeometry A.regular A.K H f := by
  have chain := inc.adjacent.pairwise
  obtain ⟨L, J, ls, eq, le⟩ := inc.initial
  refine ⟨inc.effective, inc.last, inc.contracted, inc.history, ?_, ?_, ?_⟩
  · intro E he
    obtain ⟨pos, can⟩ := t.effectiveCanonical _ (sub _ he)
    have jp := (t.effectiveCanonical J (sub J (by simp [eq]))).1
    have el : E ≤ L := by
      rw [eq] at chain he
      rcases List.mem_cons.mp he with rfl | h
      · exact le_rfl
      · exact (List.pairwise_cons.mp chain).1 _ h
    exact ⟨fun i ↦ ⟨pos i, (el i).trans ((le_add_of_nonneg_right (jp i)).trans (le i))⟩, can⟩
  · exact chain.imp fun {E D} h i ↦ h i
  · intro E D rest he
    rw [eq, List.cons.injEq, List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact fun i ↦ le i

/-- Data independent of the list of reducible fibres. S and F are downstairs. -/
structure BaseInputs (t : PointSequence A B) (R : RuledModel A.regular)
    (S F : SchemeWeilDivisor B.X) : Prop where
  canonical : R.K = A.K
  sectionPull : R.A = t.total S
  fibrePull : R.F = t.total F
  baseSpan : ∃ x y : ℤ, ∀ D, B.regular.pairing (t.down R.H) D =
    B.regular.pairing (x • S + y • F) D
  baseAdjunction : B.regular.pairing S B.K + B.regular.pairing S S = -2
  nef : ∀ i, 0 ≤ row A.regular i R.H
  big : 0 < A.regular.pairing R.H R.H
  anticanonical : 0 < -A.regular.pairing R.K R.H
  horizontal : 0 < A.regular.pairing R.F R.H
  negative : B.regular.pairing S S < 0
  orthogonal : A.regular.pairing R.A R.H = 0
  fibre : R.IsFibre R.F
  sectionDegree : fiberDegree R.ruling.g R.A = 1
  fibreVertical : fiberDegree R.ruling.g R.F = 0

/-- The centres are regrouped by fibre without imposing an order between fibres. -/
structure TowerInputs (t : PointSequence A B) (R : RuledModel A.regular)
    (S F : SchemeWeilDivisor B.X) : Prop extends BaseInputs t R S F where
  grouped : R.centres.Perm t.transforms
  cycles : ∀ f ∈ R.fibres, R.IsFibre f.cycle
  incidence : ∀ f ∈ R.fibres, Incidence A R.H f

variable {t} {R : RuledModel A.regular} {S F : SchemeWeilDivisor B.X}

theorem presentation (g : TowerInputs t R S F) : R.Presentation := by
  have mem := fun L ↦ (g.grouped.mem_iff (a := L)).mp
  refine ⟨g.nef, g.big, g.anticanonical, g.horizontal, ?_, g.orthogonal, ?_, g.fibre,
    g.sectionDegree, g.fibreVertical, ?_, g.cycles, ?_, ?_, g.grouped.nodup_iff.mpr t.distinct,
    fun L hl ↦ t.squares L (mem L hl),
    fun L hl J hj ↦ t.disjoint L (mem L hl) J (mem J hj), ?_⟩
  · rw [g.sectionPull, totalPair]
    exact g.negative
  · rw [g.canonical]
    exact A.serre
  · rw [g.sectionPull, g.canonical, canonicalPair, totalPair]
    exact g.baseAdjunction
  · intro f hf
    rw [g.canonical]
    exact t.fibreGeometry (g.incidence f hf) fun L hl ↦
      mem L (List.mem_flatMap.mpr ⟨f, hf, hl⟩)
  · intro L hl
    rw [g.fibrePull, g.sectionPull]
    exact ⟨t.vertical F L (mem L hl), t.vertical S L (mem L hl)⟩
  · rw [g.sectionPull, g.fibrePull]
    exact t.expansion R.H S F R.centres g.grouped g.baseSpan

/-- Proposition 7.5 using the intersection theory of the point sequence. -/
theorem excluded {n : ℕ} (g : TowerInputs t R S F) (rank : R.RankOne) (L : R.Lattice n)
    (cases : Alternatives R.data) (cover : R.CoverGeometry) : False :=
  RuledModel.excluded (presentation g) rank L cases cover

end PointSequence
end Surfaces.Geonormal
