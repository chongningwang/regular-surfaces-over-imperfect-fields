/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ConductorDescent
public import Surfaces.Eff.RulingStep
public import Surfaces.Eff.RulingRank
public import Surfaces.Eff.SurfaceProgram
import all Surfaces.Geonormal.TotalTransforms
import all Surfaces.Red.Models.Contractions.Run

/-! # Contracting the ruling away from the section in Proposition 7.5 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {r : NegativeRuling k A.X A.K}
  {i : CodimensionOnePoint A.X} {F : SchemeWeilDivisor A.X}

/-- On a relatively minimal ruling, subtracting the fibre degree times a section
leaves a class pulled back from the base. Its degree gives the second coefficient. -/
theorem hirzebruchSpan (min : RelMinimal A.regular r)
    (one : horizontalDegree (onPrime r.g i) = 1)
    (fib : ∀ E, A.regular.pairing F E = fiberDegree r.g E) :
    SectionFibreSpan A (primeDiv i) F := by
  intro j
  let d := fiberDegree r.g (primeDiv j)
  have deg : fiberDegree r.g (primeDiv j - d • primeDiv i) = 0 := by
    rw [map_sub, map_zsmul, fiberDegree_prime, fiberDegree_prime, one]
    simp [d, fiberDegree_prime]
  obtain ⟨M, eq⟩ := min.descent A.serre deg
  refine ⟨d, eulerDegree k M, fun E ↦ ?_⟩
  have h := fiber_pairing A.regular r.base eq E
  rw [A.regular.pairing_comm, map_sub, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul] at h
  rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, fib, smul_eq_mul, smul_eq_mul]
  change A.regular.pairing (primeDiv j) E = _
  linarith

variable [IsAlgClosed k]

/-- A reducible fibre has a component negative against K + A. Adjunction
forces that component to be a (-1)-curve disjoint from A. -/
theorem disjointComponent (one : horizontalDegree (onPrime r.g i) = 1)
    (bad : ¬ RelMinimal A.regular r) :
    ∃ j : CodimensionOnePoint A.X, IsClosed {r.g (j : A.X)} ∧
      A.regular.entry j j = -1 ∧ row A.regular j A.K = -1 ∧
      row A.regular j (primeDiv i) = 0 := by
  unfold RelMinimal at bad
  push Not at bad
  obtain ⟨l, cl, _, self⟩ := bad
  obtain ⟨D, M, rep, deg, eff, supp, conn, -⟩ := closed_fiber A.regular cl (r.connected _ cl)
  have neg : A.regular.pairing D (A.K + primeDiv i) < 0 := by
    have nz := (r.B ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed cl
    rw [A.regular.pairing_comm, fiber_pairing A.regular r.base rep, deg, map_add,
      r.degree A.serre, fiberDegree_prime, one, Nat.cast_one]
    exact mul_neg_of_neg_of_pos (by decide) (Int.natCast_pos.mpr (Nat.pos_of_ne_zero nz))
  obtain ⟨j, hj, low⟩ : ∃ j ∈ D.support, row A.regular j (A.K + primeDiv i) < 0 := by
    by_contra! bad
    rw [expand_left] at neg
    exact neg.not_ge (Finset.sum_nonneg fun j hj ↦ mul_nonneg (eff j) (bad j hj))
  have closed : IsClosed {r.g (j : A.X)} := ((supp j).mp hj).symm ▸ cl
  have sq : A.regular.entry j j < 0 := by
    by_contra! nn
    have eq := conn.isolated eff hj (flat_vertical A.regular r.base closed rep) nn l
      ((supp l).mpr rfl)
    exact self.not_ge (eq.symm ▸ nn)
  have ne : j ≠ i := by
    rintro rfl
    exact vertical_prime (k := k) closed (horizontal_dominant (by omega))
  have nonneg := (A.regular.entry_facts ne).2
  have adj := A.serre.adjunction j
  rw [weightOne] at adj
  rw [map_add, row_prime] at low
  refine ⟨j, closed, ?_⟩
  rw [row_prime]
  omega

omit [IsAlgClosed k] in
/-- The descended ruling comes with its factorization on the original base. -/
theorem descendRuling (s : Model.Step A B) (fibers : ExceptionalFibers s)
    (cl : IsClosed {r.g (s.data.e : A.X)}) :
    ∃ (q : NegativeRuling k B.X B.K) (e : q.B ≅ r.B),
      s.f ≫ q.g ≫ e.hom = r.g ∧ ∀ D, fiberDegree q.g (s.data.push D) = fiberDegree r.g D := by
  obtain ⟨g, fac, base, ctr, conn⟩ := ruling_factor s r fibers cl
  have deg := ruling_push_degree s r fac base
  have neg : fiberDegree g B.K < 0 := by
    obtain ⟨M, amp⟩ := r.ample
    have pos := Ample.positive (𝟙 r.B) k amp
    rw [intersectionNumber_def, pullback_id] at pos
    obtain ⟨J, rep⟩ := B.regular.line_surjective (pullback g M)
    have eq := Transform.line s J
    rw [rep, pullback_comp, fac] at eq
    have h := Transform.canonical s J
    rw [A.regular.pairing_comm, B.regular.pairing_comm, fiber_pairing A.regular r.base eq,
      fiber_pairing B.regular base rep] at h
    exact (mul_right_cancel₀ pos.ne' h).symm.trans_lt r.negative
  exact ⟨⟨r.B, r.over, r.curve, r.normal, r.ample, g, base, ctr, conn, neg⟩,
    Iso.refl _, by simpa using fac, deg⟩

/-- Repeatedly contract a vertical curve missing the section. The output includes
the actual map to the base and both identities of Weil divisors. -/
theorem contractSection (dual : CanonicalExists k) (res : CanonicalRestriction k)
    (can : CanonicalModel A) (bounded : ∃ n, ShortChains n A)
    (one : horizontalDegree (onPrime r.g i) = 1)
    (fib : ∀ E, A.regular.pairing F E = fiberDegree r.g E) :
    ∃ (B : Model k) (t : PointSequence A B) (q : NegativeRuling k B.X B.K)
      (e : q.B ≅ r.B) (j : CodimensionOnePoint B.X) (P : SchemeWeilDivisor B.X),
      t.morphism ≫ q.g ≫ e.hom = r.g ∧ RelMinimal B.regular q ∧
      horizontalDegree (onPrime q.g j) = 1 ∧
      (∀ E, B.regular.pairing P E = fiberDegree q.g E) ∧
      primeDiv i = t.total (primeDiv j) ∧ F = t.total P := by
  obtain ⟨n, bound⟩ := bounded
  induction n generalizing A with
  | zero => simp [ShortChains] at bound
  | succ n ih =>
    rw [ShortChains] at bound
    by_cases min : RelMinimal A.regular r
    · exact ⟨A, .base A, r, Iso.refl _, i, F, by simp [morphism], min, one, fib, rfl, rfl⟩
    obtain ⟨l, cl, sq, neg, miss⟩ := disjointComponent one min
    obtain ⟨B, s, canB, -, fibers, eq⟩ :=
      contraction_step_at dual res can (by omega : A.regular.entry l l < 0) (by omega)
    subst l
    obtain ⟨q, e, fac, deg⟩ := descendRuling s fibers cl
    have w := weightOne A s.data.e
    have keep : ∃ j, s.data.push (primeDiv i) = primeDiv j := by
      rcases s.data.cover i with h | ⟨j, hj⟩
      · subst i
        rw [row_prime] at miss
        omega
      · exact ⟨j, by rw [← hj]; exact s.data.keep j 1⟩
    obtain ⟨j, keep⟩ := keep
    have sec := deg (primeDiv i)
    rw [keep, fiberDegree_prime, fiberDegree_prime, one] at sec
    have pullS : Transform.pull s (primeDiv j) = primeDiv i := by
      rw [← keep, Transform.decompose s w, miss, zero_smul, add_zero]
    have orth : row A.regular s.data.e F = 0 := by
      change A.regular.pairing (primeDiv s.data.e) F = 0
      rw [A.regular.pairing_comm, fib, ← deg, primeDiv, s.data.erase, map_zero]
    have pullF : Transform.pull s (s.data.push F) = F := by
      rw [Transform.decompose s w, orth, zero_smul, add_zero]
    have fibre (E) : B.regular.pairing (s.data.push F) E = fiberDegree q.g E := by
      rw [← Transform.pair s, pullF, fib, ← deg, Transform.push]
    obtain ⟨C, t, u, a, m, P, comm, minimal, hd, pair, st, ft⟩ :=
      ih canB (show horizontalDegree (onPrime q.g j) = 1 by omega) fibre (bound B s)
    refine ⟨C, .step s w t, u, a ≪≫ e, m, P, ?_, minimal, hd, pair, ?_, ?_⟩
    · rw [morphism, Iso.trans_hom, Category.assoc, ← Category.assoc u.g,
        ← Category.assoc t.morphism, comm, fac]
    · rw [total, ← st, pullS]
    · rw [total, ← ft, pullF]

/-- Adjunction on the source section, using its isomorphism to the rational base. -/
theorem rationalAdjunction (one : horizontalDegree (onPrime r.g i) = 1)
    (gen : Scheme.genus k r.B = 0) :
    A.regular.pairing (primeDiv i) A.K + A.regular.pairing (primeDiv i) (primeDiv i) = -2 := by
  let _ := curveOver k i
  have := section_iso A.regular r.base one
  have : (onPrime r.g i).IsOver (Spec (.of k)) := by
    constructor
    erw [onPrime, Category.assoc, r.base]
    rfl
  have zero : curveGenus k i = 0 := by
    dsimp only [curveGenus]
    rw [Scheme.Hom.finrank_cohomology_trivial_of_isIso (onPrime r.g i) k 1]
    rw [Scheme.genus_def] at gen
    exact gen
  change row A.regular i A.K + row A.regular i (primeDiv i) = -2
  rw [row_prime, A.serre.adjunction, zero, weightOne]
  norm_num

open Scheme.Hom in
theorem degreeOneFibre (r : NegativeRuling k A.X A.K) :
    ∃ (F : SchemeWeilDivisor A.X) (L : LineBundleClass r.B),
      A.regular.line F = pullback r.g L ∧ eulerDegree k L = 1 := by
  let π := r.B ↘ Spec (.of k)
  let : JacobsonSpace r.B := LocallyOfFiniteType.jacobsonSpace π
  obtain ⟨b, -, closed⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := r.B))
    isClosed_univ.isLocallyClosed
  have cl : IsClosed {b} := mem_closedPoints_iff.mp closed
  have deg := residueDegree_eq_one_of_section (pointOfClosedPoint_comp π b cl)
    (IsLocalRing.closedPoint k)
  erw [pointOfClosedPoint_apply π b cl (IsLocalRing.closedPoint k)] at deg
  obtain ⟨F, M, rep, eq, -⟩ := closed_fiber A.regular cl (r.connected _ cl)
  exact ⟨F, M, rep, by rw [eq, deg, Nat.cast_one]⟩

/-- The relatively minimal endpoint has the section and fibre classes needed
for Proposition 7.5. Adjunction descends through the entire sequence. -/
theorem towerOfRuling {Z : Scheme.{u}} {μ : A.X ⟶ Z} [IsModification μ]
    (theory : ResolutionTheory k) (can : CanonicalModel A) (bounded : ∃ n, ShortChains n A)
    {H : SchemeWeilDivisor A.X} {p e : ℕ}
    (gen : Scheme.genus k r.B = 0) (one : horizontalDegree (onPrime r.g i) = 1)
    (fib : ∃ L : LineBundleClass r.B, A.regular.line F = pullback r.g L ∧ eulerDegree k L = 1)
    (exceptional : IsClosed {μ (i : A.X)}) :
    ∃ (B : Model k) (t : PointSequence A B) (q : NegativeRuling k B.X B.K)
      (a : q.B ≅ r.B) (j : CodimensionOnePoint B.X) (P : SchemeWeilDivisor B.X),
      t.morphism ≫ q.g ≫ a.hom = r.g ∧ RelMinimal B.regular q ∧
      horizontalDegree (onPrime q.g j) = 1 ∧
      SectionTower μ t ⟨A.K, r, H, primeDiv i, F, [], p, e⟩ (primeDiv j) P := by
  let R : RuledModel A.regular := ⟨A.K, r, H, primeDiv i, F, [], p, e⟩
  obtain ⟨B, t, q, a, j, P, fac, min, sec, pair, st, ft⟩ :=
    contractSection theory.canonical (WeilRestriction.cartier theory.restrict) can bounded one
      (R.fibrePair fib)
  refine ⟨B, t, q, a, j, P, fac, min, sec, rfl, fib, ?_, st, ft, ?_, hirzebruchSpan min sec pair⟩
  · refine ⟨i, (mem_horizontals _).mpr ⟨exceptional, ?_⟩, rfl⟩
    exact fun cl ↦ vertical_prime (k := k) (g := r.g) cl (horizontal_dominant (by omega))
  · rw [← t.canonicalPair, ← t.totalPair, ← st]
    exact rationalAdjunction one gen

end Surfaces.Geonormal.PointSequence
