/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.ResolutionGeometry
public import Surfaces.Red.GeometricReduction

/-! # From resolution and ruling geometry to Theorem 1.2 -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface Canonical Modification

universe u

variable {k l : Type u} [Field k] [Field l] {X Z : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ}

section Comparison

variable [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
  {base : Z ⟶ Spec (.of l)} (A : Desingularization base)

/-- Effective exceptional corrections preserve avoidance at strict primes. -/
theorem MovingComparison.avoid (moving : MovingComparison l) (minimal : A.Minimal)
    {M : SchemeWeilDivisor Z} (mov : Movable M) :
    let _ := A.regular.integral
    ∃ M' ∈ (orders Z).completeLinearSystem M, ∀ j ∈ M'.support,
      ∃ H : SchemeWeilDivisor A.Y, (∀ i, 0 ≤ H i) ∧ H (strictPrime A.σ j) = 0 ∧
        A.regular.pairing H = A.regular.pairing (strict A.σ M') := by
  have := A.regular.integral
  obtain ⟨M', mem, avoid⟩ := moving A minimal M mov
  refine ⟨M', mem, fun j hj ↦ ?_⟩
  obtain ⟨H, member, miss, E, pos, off, eq⟩ := avoid j hj
  have eff := strict_effective A.σ ((orders Z).mem_completeLinearSystem.mp member).1
  exact ⟨_, fun i ↦ add_nonneg (eff i) (pos i),
    by rw [Finsupp.add_apply, strict_coeff, miss, off, add_zero], eq⟩

/-- The lift of a movable representative gives the correction on every reachable model. -/
theorem Model.StrictLift.terminal_correction {Y B : Model l} {σ : Y.X ⟶ Z}
    [IsModification σ] {D M M' F : SchemeWeilDivisor Z}
    (T : Y.StrictLift σ D M') (h : RegularSurface k X)
    (π : Z ⟶ X) [IsFinite π] {ω : InvertibleSheaf X}
    (zero : TestDegrees k X ω (· = 0)) (Q : Scheme.CartierDivisor Z)
    (pull : Q.toLineBundleClass = LineBundleClass.pullback π (LineBundleClass.mk ω))
    (multiples : Exceptional.CartierMultiples Z)
    (mem : M' ∈ (orders Z).completeLinearSystem M) (ne : M' ≠ 0) (fixed : 0 ≤ F)
    (eq : Q.toWeilDivisor = D + (p - 1) • (M + F)) (reach : Y.Reaches B) :
    B.Correction p := by
  obtain ⟨P, pe, pc⟩ := move_cartier Q mem (p - 1)
  obtain ⟨lift⟩ := T.lift h π zero P (pc.trans pull) multiples
    ((orders Z).mem_completeLinearSystem.mp mem).1 ne fixed
  apply Model.transport reach
  apply lift.correction
  rw [pe, eq, add_assoc, ← smul_add]
  congr 2
  abel

end Comparison

variable [ExpChar k p]

/-- A proper height-one field extension forces the ground field to be infinite.
This is independent of geometric reducedness and of any surface. -/
theorem Frobenius.HeightOne.infinite_base {K : Type u} [Field K] [Algebra k K]
    [FiniteDimensional k K] (height : Frobenius.HeightOne p (algebraMap k K))
    (degree : 1 < Module.finrank k K) : Infinite k := by
  refine ⟨fun finite ↦ ?_⟩
  have := Canonical.inseparable height
  exact degree.ne' (Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    (IsPurelyInseparable.bijective_algebraMap_of_isSeparable k K))

private theorem resolve_change_of_rulings [Infinite k]
    (existence : ResolutionExistence k p)
    (canonical : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
      CanonicalComparison l)
    (moving : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
      MovingComparison l)
    (terminal : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
      TerminalRulings l p)
    (curve : ∀ (l : Type u) [Field l] [Algebra k l] [FiniteDimensional k l] [Infinite l],
      RulingLaw l p fun {Y _ _} _ σ m ↦ Y.SectionFiber σ m p)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (zero : TestDegrees k X ω (· = 0))
    (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K]
    (height : Frobenius.HeightOne p (algebraMap k K)) :
    let N := h.normalizedChange K (Spec.algebraMap k K)
    (∀ (l : Type u) [Field l] (base : N.Y ⟶ Spec (.of l)) (A : Desingularization base),
      Module.Finite ℤ A.regular.pairing.range) →
    ResolveCanonical ω N p := by
  intro N fg
  obtain ⟨l, field', base, desing⟩ := existence X h K height
  refine ⟨l, field', base, desing, ?_⟩
  intro A minimal cartier D M F Q dual mov ne fixed eq pull
  have := N.integral
  have := N.normal
  have := N.proper
  have := isNoetherian_of_finiteType
    (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K))
  let _ : N.Y.Over (Spec (.of K)) :=
    ⟨N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K)⟩
  have : IsProper (N.Y ↘ Spec (.of K)) := N.proper
  have := N.finite
  have : IsFinite (Spec.algebraMap k K) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let π := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
  have := h.proper
  obtain ⟨algebra, dim, _⟩ := A.regular.factor_base ((A.σ ≫ π) ≫ X ↘ Spec (.of k))
  have : Infinite l := Infinite.of_injective _ (algebraMap k l).injective
  have := A.regular.integral
  have : ∀ t : CodimensionOnePoint N.Y,
      IsDiscreteValuationRing (N.Y.presheaf.stalk (t : N.Y)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨P, η, dual', rep, strictK⟩ := canonical l A minimal K D dual
  obtain ⟨M', mem, avoid⟩ := MovingComparison.avoid A (moving l) minimal mov
  have serre := A.regular.serreTheory dual' rep
  let Y : Model l := ⟨A.Y, A.over, A.regular, P, serre⟩
  have strictLift : Nonempty (Y.StrictLift A.σ D M') :=
    minimal.strictLift A.regular.castelnuovo serre strictK avoid
  refine ⟨M', mem, P, serre, strictLift, fg l base A, ?_⟩
  intro B reach stop
  have multiples : Exceptional.CartierMultiples N.Y := by
    intro a
    obtain ⟨C, coeff, _⟩ := cartier (Finsupp.single a 1)
    exact ⟨p, C, expChar_pos k p, coeff⟩
  have corr := strictLift.some.terminal_correction h π zero Q pull multiples mem
    (nonzero_member K mov.1 ne mem) fixed.1 eq reach
  rcases terminal l Y B reach stop corr with pt | ruling
  · exact .inl pt
  right
  obtain ⟨r⟩ := ruling
  exact curve l A minimal P η dual' rep B reach stop r cartier D M F Q
    strictK mov ne fixed eq (fun i ↦ by
      rw [pull]
      exact h.resolution_degree A.regular π A.σ zero i)

/-- Construct the resolution data on any normalized height-one change over an
infinite ground field, even when the original fiber product is reduced.
The bundle need only have degree zero on all curves. -/
theorem ResolutionGeometry.resolve_change [Infinite k] (G : ResolutionGeometry k p)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (zero : TestDegrees k X ω (· = 0))
    (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K]
    (height : Frobenius.HeightOne p (algebraMap k K)) :
    let N := h.normalizedChange K (Spec.algebraMap k K)
    (∀ (l : Type u) [Field l] (base : N.Y ⟶ Spec (.of l)) (A : Desingularization base),
      Module.Finite ℤ A.regular.pairing.range) →
    ResolveCanonical ω N p := by
  refine resolve_change_of_rulings G.existence G.canonical G.moving G.terminal ?_ h ω zero K height
  intro l field alg dim inf Z integral normal noeth dvr base A minimal P η dual' rep
    _ Y B reach stop r cartier D M F Q strictK mov ne fixed eq rows
  obtain ⟨ι, fintype, dec, R, ⟨S⟩⟩ :=
    G.sectionData l A minimal P η dual' rep B reach stop r cartier D M F Q
      strictK mov ne fixed eq rows
  classical
  obtain ⟨support⟩ := S.support (G.supports l)
  exact .mk R S.canonical support (S.reducible (G.fibers l)
    (fun i ↦ minimal.no_first_kind _ (S.closed i)))

/-- The numerical route excludes the ruling before returning the terminal
alternatives. No global representative of any of the three cleared divisors
is constructed or needed in this branch. -/
theorem IntersectionGeometry.resolve_change [Infinite k] (G : IntersectionGeometry k p)
    (hp : 7 ≤ p)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (zero : TestDegrees k X ω (· = 0))
    (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K]
    (height : Frobenius.HeightOne p (algebraMap k K)) :
    let N := h.normalizedChange K (Spec.algebraMap k K)
    (∀ (l : Type u) [Field l] (base : N.Y ⟶ Spec (.of l)) (A : Desingularization base),
      Module.Finite ℤ A.regular.pairing.range) →
    ResolveCanonical ω N p := by
  refine resolve_change_of_rulings G.existence G.canonical G.moving G.terminal ?_ h ω zero K height
  intro l field alg dim inf Z integral normal noeth dvr base A minimal P η dual' rep
    _ Y B reach stop r cartier D M F Q strictK mov ne fixed eq rows
  obtain ⟨ι, fintype, dec, R, ⟨I⟩⟩ :=
    G.sectionData l A minimal P η dual' rep B reach stop r cartier D M F Q
      strictK mov ne fixed eq rows
  exact (I.exclude hp (G.supports l) (G.fibers l)
    (fun i closed ↦ minimal.no_first_kind (R.e i) closed)).elim

/-- Use the intersection formulation for the resolution hypothesis in Theorem 1.2. -/
theorem IntersectionGeometry.resolve (G : IntersectionGeometry k p) :
    ResolutionHypothesis k X p := by
  intro hp h ω _can zero K field alg fin height degree _bad
  have := height.infinite_base (lt_of_lt_of_le (by nlinarith) degree)
  exact G.resolve_change hp h ω zero K height

/-- Specialize the construction to the original input. Only the extension degree
is needed to supply infinitude. The nonreducedness premise is unused. -/
theorem ResolutionGeometry.resolve (G : ResolutionGeometry k p) :
    ResolutionHypothesis k X p := by
  intro hp h ω _can zero K field alg fin height degree _bad
  have := height.infinite_base (lt_of_lt_of_le (by nlinarith) degree)
  exact G.resolve_change h ω zero K height

end Surfaces.Red
