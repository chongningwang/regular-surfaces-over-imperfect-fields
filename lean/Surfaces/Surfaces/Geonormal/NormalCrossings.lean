/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.FibreIncidence
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Normal crossings in the ruling of Geonormal, Proposition 7.5

Start with a reduced prime fibre. Adjunction controls the multiplicity of every
strict transform. The intersection graph remains triangle-free since blowing up
a meeting separates the two branches. Multiplicities of the whole fibre are
unrestricted throughout.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k}

/-- A condition on the support. The triangle condition is stronger than the absence
of triple points and is preserved for the fibres considered here. -/
structure Configuration (A : Model k) (D : SchemeWeilDivisor A.X) : Prop where
  genus : ∀ i ∈ D.support, curveGenus k i = 0
  bound : ∀ i ∈ D.support, ∀ j ∈ D.support, i ≠ j → A.regular.entry i j ≤ 1
  triangle : ∀ i ∈ D.support, ∀ j ∈ D.support, ∀ l ∈ D.support,
    i ≠ j → i ≠ l → j ≠ l →
    0 < A.regular.entry i j → 0 < A.regular.entry i l → 0 < A.regular.entry j l → False

namespace Configuration

variable (s : Model.Step A B) (one : weight k s.data.e = 1)

abbrev contact (i : CodimensionOnePoint B.X) := A.regular.entry s.data.e (s.data.strict i)

theorem nonneg (i : CodimensionOnePoint B.X) : 0 ≤ contact s i :=
  (A.regular.entry_facts (s.data.separate i).symm).2

include one in
theorem strictPair (i j : CodimensionOnePoint B.X) :
    A.regular.entry (s.data.strict i) (s.data.strict j) + contact s i * contact s j =
      B.regular.entry i j := by
  have h := Transform.correction s one (Finsupp.single (s.data.strict i) 1)
    (Finsupp.single (s.data.strict j) 1)
  simpa only [Transform.exceptional, s.data.keep, pairing_single, one_mul] using h

theorem strictCanonical (i : CodimensionOnePoint B.X) :
    row A.regular (s.data.strict i) A.K = row B.regular i B.K + contact s i := by
  rw [row, A.regular.pairing_comm, discrepancy_degree s, s.data.keep,
    B.regular.pairing_comm, row, pairing_single, one_mul, one_mul]

variable [IsAlgClosed k]

include one in
/-- Adjunction gives 2g' + m(m-1) = 0 on the strict transform of a rational branch. -/
theorem strictGenus (i : CodimensionOnePoint B.X) (zero : curveGenus k i = 0) :
    curveGenus k (s.data.strict i) = 0 ∧ (contact s i = 0 ∨ contact s i = 1) := by
  have before := B.serre.adjunction i
  have after := A.serre.adjunction (s.data.strict i)
  rw [weightOne, zero] at before
  rw [weightOne, strictCanonical] at after
  have pair := strictPair s one i i
  have lo := nonneg s i
  by_cases large : 2 ≤ contact s i
  · have h := mul_le_mul_of_nonneg_right large lo
    omega
  have bit : contact s i = 0 ∨ contact s i = 1 := by omega
  refine ⟨?_, bit⟩
  rcases bit with h | h <;> rw [h] at pair after <;> omega

variable {D : SchemeWeilDivisor B.X} (c : Configuration B D)

omit [IsAlgClosed k] in
include c one in
theorem separated (i) (hi : i ∈ D.support) (j) (hj : j ∈ D.support) (ne : i ≠ j)
    (a : 0 < contact s i) (b : 0 < contact s j) :
    0 < B.regular.entry i j ∧ A.regular.entry (s.data.strict i) (s.data.strict j) = 0 := by
  have ub := c.bound i hi j hj ne
  have lb := (A.regular.entry_facts (s.data.strict.injective.ne ne)).2
  have eq := strictPair s one i j
  have := mul_pos a b
  omega

include c one in
/-- No third branch can meet the new exceptional curve. Any two such branches
were adjacent before the blowup, so three would have formed a triangle. -/
theorem transverse : Transverse s D := by
  classical
  let J := D.support.filter (fun i ↦ 0 < contact s i)
  have mem (i) : i ∈ J ↔ i ∈ D.support ∧ 0 < contact s i := Finset.mem_filter
  refine ⟨J, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · by_contra! bad
    obtain ⟨i, hi, j, hj, l, hl, ij, il, jl⟩ := Finset.two_lt_card.mp bad
    obtain ⟨di, a⟩ := (mem i).mp hi
    obtain ⟨dj, b⟩ := (mem j).mp hj
    obtain ⟨dl, d⟩ := (mem l).mp hl
    exact c.triangle i di j dj l dl ij il jl
      (separated s one c i di j dj ij a b).1
      (separated s one c i di l dl il a d).1
      (separated s one c j dj l dl jl b d).1
  · intro i hi
    obtain ⟨di, a⟩ := (mem i).mp hi
    exact (strictGenus s one i (c.genus i di)).2.resolve_left a.ne'
  · intro i di hi
    exact le_antisymm (not_lt.mp fun h ↦ hi ((mem i).mpr ⟨di, h⟩)) (nonneg s i)

omit [IsAlgClosed k] in
include one in
private theorem strictLe (i j : CodimensionOnePoint B.X) :
    A.regular.entry (s.data.strict i) (s.data.strict j) ≤ B.regular.entry i j := by
  exact (le_add_of_nonneg_right (mul_nonneg (nonneg s i) (nonneg s j))).trans_eq
    (strictPair s one i j)

include one in
/-- A new vertex either attaches to one old vertex or subdivides an edge.
The same proof also covers a centre away from the fibre. -/
theorem step {F : SchemeWeilDivisor A.X} (old : Configuration B (s.data.push F)) :
    Configuration A F := by
  have classify (i) (hi : i ∈ F.support) :
      i = s.data.e ∨ ∃ j ∈ (s.data.push F).support, s.data.strict j = i := by
    rcases s.data.cover i with rfl | ⟨j, rfl⟩
    · exact .inl rfl
    have h : F (s.data.strict j) ≠ 0 := Finsupp.mem_support_iff.mp hi
    exact .inr ⟨j, Finsupp.mem_support_iff.mpr h, rfl⟩
  have bound (j) (hj : j ∈ (s.data.push F).support) : contact s j ≤ 1 := by
    rcases (strictGenus s one j (old.genus j hj)).2 with h | h <;> omega
  constructor
  · intro i hi
    rcases classify i hi with rfl | ⟨j, hj, rfl⟩
    · let _ := curveOver k s.data.e
      exact s.data.first.finrank_cohomology_one_trivial_eq_zero k
    · exact (strictGenus s one j (old.genus j hj)).1
  · intro i hi j hj ne
    rcases classify i hi with rfl | ⟨a, ha, rfl⟩ <;>
      rcases classify j hj with rfl | ⟨b, hb, rfl⟩
    · contradiction
    · exact bound b hb
    · rw [entry_comm]
      exact bound a ha
    · exact (strictLe s one a b).trans (old.bound a ha b hb (fun e ↦ ne (congrArg _ e)))
  · intro i hi j hj l hl ij il jl x y z
    rcases classify i hi with rfl | ⟨a, ha, rfl⟩ <;>
      rcases classify j hj with rfl | ⟨b, hb, rfl⟩ <;>
      rcases classify l hl with rfl | ⟨d, hd, rfl⟩ <;> try contradiction
    · exact z.ne' (separated s one old b hb d hd (fun e ↦ jl (congrArg _ e)) x y).2
    · rw [entry_comm] at x
      exact y.ne' (separated s one old a ha d hd (fun e ↦ il (congrArg _ e)) x z).2
    · rw [entry_comm] at y z
      exact x.ne' (separated s one old a ha b hb (fun e ↦ ij (congrArg _ e)) y z).2
    · exact old.triangle a ha b hb d hd (fun e ↦ ij (congrArg _ e))
        (fun e ↦ il (congrArg _ e)) (fun e ↦ jl (congrArg _ e))
        (x.trans_le (strictLe s one a b)) (y.trans_le (strictLe s one a d))
        (z.trans_le (strictLe s one b d))

end Configuration

variable [IsAlgClosed k] {t : PointSequence A B} {F : SchemeWeilDivisor A.X}

/-- Starting with a prime genus-zero fibre suffices for all the crossing tests. -/
theorem crossingsOfPrime (i : CodimensionOnePoint B.X)
    (base : t.down F = Finsupp.single i 1) (zero : curveGenus k i = 0) :
    t.SimpleFibre F ∧ Configuration A F := by
  induction t with
  | base X =>
    rw [down] at base
    subst F
    have only (j) (hj : j ∈ (Finsupp.single i (1 : ℤ)).support) : j = i := by
      simpa using hj
    rw [SimpleFibre]
    refine ⟨⟨i, rfl⟩, fun j hj ↦ (only j hj).symm ▸ zero, ?_, ?_⟩
    · intro j hj l hl ne
      exact (ne ((only j hj).trans (only l hl).symm)).elim
    · intro j hj l hl _ _ ne
      exact (ne ((only j hj).trans (only l hl).symm)).elim
  | step s one u ih =>
    rw [down] at base
    obtain ⟨simple, conf⟩ := ih i base zero
    rw [SimpleFibre]
    exact ⟨⟨conf.transverse s one, simple⟩, conf.step s one⟩

open Scheme.Modules in
private theorem regular_genus_zero {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsCurveOver k] (zero : Scheme.genus k C = 0) : TauCeti.AlgebraicGeometry.IsRegular C := by
  let N := (C.fromSpecStalk (genericPoint C)).normalization
  let a : N ⟶ C := (C.fromSpecStalk (genericPoint C)).fromNormalization
  let _ : N.Over (Spec (.of k)) := ⟨a ≫ C ↘ Spec (.of k)⟩
  have : a.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsFinite a :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (C ↘ Spec (.of k))
  have := Scheme.IsCurveOver.isNoetherian k C
  have : N.IsCurveOver k := Scheme.IsCurveOver.of_isModification k a
  have constants : Function.Surjective (baseRingToGlobalSections k N) := by
    intro x
    have cl := N.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace k
    obtain ⟨z, rfl⟩ := cl.2 x
    refine ⟨(Scheme.ΓSpecIso (.of k)).hom z, ?_⟩
    rw [baseRingToGlobalSections_apply]
    simp
  have eq := Scheme.genus_eq_add_finrank_globalSections_cokernel_of_surjective k a constants
  apply (Scheme.IsCurveOver.isRegular_iff_finrank_globalSections_cokernel_fromNormalization_eq_zero
    k).mpr
  unfold a at eq
  omega

/-- All reduced components are smooth rational curves, including after repeated blowups. -/
theorem Configuration.projective (c : Configuration A F) (i) (hi : i ∈ F.support) :
    let _ := curveOver k i
    ∃ e : (prime i).subscheme ≅ projectiveLine k, e.hom.IsOver (Spec (.of k)) := by
  intro over
  have := A.regular.prime_curve i
  have hg : Scheme.genus k (prime i).subscheme = 0 := by
    rw [Scheme.genus_def]
    exact c.genus i hi
  have := regular_genus_zero hg
  have := Scheme.IsCurveOver.isNoetherian k (prime i).subscheme
  have (j : CodimensionOnePoint (prime i).subscheme) :
      IsDiscreteValuationRing ((prime i).subscheme.presheaf.stalk (j : (prime i).subscheme)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ j.property
  obtain ⟨x, _, hx⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty (α := (prime i).subscheme))
  exact (prime i).subscheme.exists_iso_projectiveLine_of_genus_eq_zero_of_section
    (c.genus i hi) (pointOfClosedPoint_comp ((prime i).subscheme ↘ Spec (.of k)) x hx)

omit [IsAlgClosed k] in
private theorem meets {i j : CodimensionOnePoint A.X} (ne : i ≠ j)
    {x : A.X} (hi : x ∈ (prime i).support) (hj : x ∈ (prime j).support) :
    0 < A.regular.entry i j := by
  rw [(A.regular.entry_incidence ne).2.2]
  change x ∈ ((prime i).support : Set A.X) at hi
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι] at hi
  obtain ⟨y, rfl⟩ := hi
  exact ⟨y, hj⟩

omit [IsAlgClosed k] in
/-- A common point would give three edges in the intersection graph. -/
theorem Configuration.noTriple (c : Configuration A F) (i) (hi : i ∈ F.support)
    (j) (hj : j ∈ F.support) (l) (hl : l ∈ F.support)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (x : A.X)
    (a : x ∈ (prime i).support) (b : x ∈ (prime j).support) (d : x ∈ (prime l).support) :
    False :=
  c.triangle i hi j hj l hl ij il jl (meets ij a b) (meets il a d) (meets jl b d)

omit [IsAlgClosed k] in
/-- The scheme-theoretic intersection of two meeting components is Spec k. -/
theorem Configuration.reducedMeeting (c : Configuration A F) (i) (hi : i ∈ F.support)
    (j) (hj : j ∈ F.support) (ne : i ≠ j)
    {x : A.X} (a : x ∈ (prime i).support) (b : x ∈ (prime j).support) :
    let _ := curveOver k i
    IsIso (((prime j).comap (prime i).subschemeι).subschemeι ≫
      (prime i).subscheme ↘ Spec (.of k)) := by
  intro over
  have := A.regular.prime_curve i
  have := A.regular.regularScheme
  have := A.regular.proper
  have dim : RelativeDimensionLE 1 ((prime i).subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (A.regular.curveDim i).le
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    k (X := (prime i).subscheme) (A.regular.curveDim i).le
  have cut := (A.regular.cartier j).comap_subschemeι_vanishingIdeal_closure_singleton_of_ne ne
  have : IsFinite (((prime j).comap (prime i).subschemeι).subschemeι ≫
      (prime i).subscheme ↘ Spec (.of k)) := cut.isFinite_subschemeι_comp
  apply (Scheme.Hom.isIso_iff_finrank_eq _).mpr
  funext z
  have eq : A.regular.entry i j = 1 :=
    le_antisymm (c.bound i hi j hj ne) (by have := meets (A := A) ne a b; omega)
  rw [entry, intersectionNumber_inv_mk_toInvertibleSheaf k _ (A.regular.cartier j) cut z] at eq
  exact_mod_cast eq

end Surfaces.Geonormal.PointSequence
