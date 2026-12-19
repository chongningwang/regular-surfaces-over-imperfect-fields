/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Assembly
public import Surfaces.Red.Canonical.Model
public import Surfaces.Red.Models.Local.ContractionCriterion

/-! # Reduction using the global canonical formula and minimization -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface
open scoped TensorProduct

universe u

variable {k : Type u} [Field k] {X Z : Scheme.{u}} [X.Over (Spec (.of k))] {p : ℕ}

section Geometry

open Canonical

variable [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]

/-- Data on a relatively minimal resolution needed to run the numerical argument. -/
@[expose] def Desingularization.Geometry {base : Z ⟶ Spec (.of k)} (A : Desingularization base)
    (D M : SchemeWeilDivisor Z)
    (m : SchemeWeilDivisor Z → LineBundleClass Z) (p : ℕ) : Prop :=
  ∃ M' ∈ (orders Z).completeLinearSystem M,
  ∃ (K : SchemeWeilDivisor A.Y) (serre : A.regular.SerreTheory K),
    let B : Model k := ⟨A.Y, A.over, A.regular, K, serre⟩
    Nonempty (B.StrictLift A.σ D M') ∧
    Module.Finite ℤ (LinearMap.range A.regular.pairing) ∧
    ∀ C, B.Reaches C → C.Terminal → C.Point ∨ B.SectionFiber A.σ m p

/-- Construct the geometric input using the absolute contraction criterion.
The strict-transform comparisons carry no numerical minimality hypothesis. -/
theorem Desingularization.Minimal.geometry {base : Z ⟶ Spec (.of k)}
    {A : Desingularization base} (minimal : A.Minimal) (contract : Castelnuovo k A.Y)
    {D M M' : SchemeWeilDivisor Z} {m : SchemeWeilDivisor Z → LineBundleClass Z}
    (mem : M' ∈ (orders Z).completeLinearSystem M)
    {K : SchemeWeilDivisor A.Y} (serre : A.regular.SerreTheory K)
    (canonical : let _ := A.regular.integral; ∀ j, K (Modification.strictPrime A.σ j) = D j)
    (avoid : let _ := A.regular.integral
      ∀ j ∈ M'.support, ∃ H : SchemeWeilDivisor A.Y, (∀ i, 0 ≤ H i) ∧
        H (Modification.strictPrime A.σ j) = 0 ∧
        A.regular.pairing H = A.regular.pairing (Modification.strict A.σ M'))
    (finite : Module.Finite ℤ (LinearMap.range A.regular.pairing))
    (ends : let B : Model k := ⟨A.Y, A.over, A.regular, K, serre⟩
      ∀ C, B.Reaches C → C.Terminal → C.Point ∨ B.SectionFiber A.σ m p) :
    A.Geometry D M m p :=
  ⟨M', mem, K, serre, minimal.strictLift contract serre canonical avoid, finite, ends⟩

/-- Relative minimality now supplies the exceptional-curve exclusion.
The remaining comparisons concern the canonical and moving divisors. -/
theorem Desingularization.Minimal.geometry_of_comparisons
    {base : Z ⟶ Spec (.of k)}
    {A : Desingularization base} (minimal : A.Minimal)
    {D M M' : SchemeWeilDivisor Z} {m : SchemeWeilDivisor Z → LineBundleClass Z}
    (mem : M' ∈ (orders Z).completeLinearSystem M)
    {K : SchemeWeilDivisor A.Y} (serre : A.regular.SerreTheory K)
    (canonical : let _ := A.regular.integral; ∀ j, K (Modification.strictPrime A.σ j) = D j)
    (avoid : let _ := A.regular.integral
      ∀ j ∈ M'.support, ∃ H : SchemeWeilDivisor A.Y, (∀ i, 0 ≤ H i) ∧
        H (Modification.strictPrime A.σ j) = 0 ∧
        A.regular.pairing H = A.regular.pairing (Modification.strict A.σ M'))
    (finite : Module.Finite ℤ (LinearMap.range A.regular.pairing))
    (ends : let B : Model k := ⟨A.Y, A.over, A.regular, K, serre⟩
      ∀ C, B.Reaches C → C.Terminal → C.Point ∨ B.SectionFiber A.σ m p) :
    A.Geometry D M m p :=
  minimal.geometry A.regular.castelnuovo mem serre canonical avoid finite ends

theorem Desingularization.resolved {base : Z ⟶ Spec (.of k)} (A : Desingularization base)
    {l : Type u} [Field l] {S : Scheme.{u}} [S.Over (Spec (.of l))]
    (h : RegularSurface l S) (π : Z ⟶ S) [IsFinite π]
    {ω : InvertibleSheaf S} (zero : TestDegrees l S ω (· = 0)) (Q : Scheme.CartierDivisor Z)
    (pull : Q.toLineBundleClass = LineBundleClass.pullback π (LineBundleClass.mk ω))
    (multiples : Exceptional.CartierMultiples Z)
    {D M F : SchemeWeilDivisor Z}
    {m : SchemeWeilDivisor Z → LineBundleClass Z}
    (nz : ∀ M' ∈ (orders Z).completeLinearSystem M, M' ≠ 0)
    (fixed : 0 ≤ F) (eq : Q.toWeilDivisor = D + (p - 1) • (M + F))
    (geom : ∀ B : Desingularization base, B.Minimal → B.Geometry D M m p) :
    ∃ M', Model.Resolved D M' F (D + (p - 1) • (M' + F)) Q.toLineBundleClass m p := by
  obtain ⟨B, _, _, minimal⟩ := A.exists_minimal
  obtain ⟨M', mem, K, serre, ⟨lift⟩, fin, ends⟩ := geom B minimal
  have pos := ((orders Z).mem_completeLinearSystem.mp mem).1
  obtain ⟨P, pe, pc⟩ := Modification.move_cartier Q mem (p - 1)
  have lifted := lift.lift h π zero P (pc.trans pull) multiples pos (nz M' mem) fixed
  have change : Q.toWeilDivisor + (p - 1) • (M' - M) = D + (p - 1) • (M' + F) := by
    rw [eq, add_assoc, ← smul_add]
    congr 2
    abel
  refine ⟨M', ?_⟩
  rw [pe, change, pc] at lifted
  exact Model.Resolved.of_lift ⟨B.Y, B.over, B.regular, K, serre⟩ B.σ
    lifted fin ends

end Geometry

variable [ExpChar k p]

/-- The starting resolution can be arbitrary. Geometry is needed only after
minimization and only for a divisor that represents duality over the witness field. -/
@[expose] def ResolveCanonical (ω : InvertibleSheaf X) {K : Type u} [Field K] [Algebra k K]
    (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k))) (p : ℕ) : Prop :=
  let _ := N.integral
  let _ := N.normal
  let _ := N.proper
  let _ := isNoetherian_of_finiteType
    (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K))
  let _ : N.Y.Over (Spec (.of K)) :=
    ⟨N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K)⟩
  let _ : ∀ t : CodimensionOnePoint N.Y,
      IsDiscreteValuationRing (N.Y.presheaf.stalk (t : N.Y)) :=
    let _ := N.normal
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
  let L := LineBundleClass.pullback f (LineBundleClass.mk ω)
  ∃ (l : Type u) (_ : Field l) (base : N.Y ⟶ Spec (.of l)), Nonempty (Desingularization base) ∧
    ∀ (A : Desingularization base), A.Minimal →
    ∀ (cartier : ∀ B : SchemeWeilDivisor N.Y, ∃! C : Scheme.CartierDivisor N.Y,
        C.toWeilDivisor = p • B)
      (D M F : SchemeWeilDivisor N.Y) (Q : Scheme.CartierDivisor N.Y),
      Canonical.TopDual K N.Y D.sheaf → Canonical.Movable M → M ≠ 0 → Canonical.Fixed (M + F) F →
      Q.toWeilDivisor = D + (p - 1) • (M + F) → Q.toLineBundleClass = L →
      A.Geometry D M (fun B ↦ (cartier B).exists.choose.toLineBundleClass) p

/-- Remaining hypotheses for the finite witness approach. -/
structure ResolutionInputs (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) [ExpChar k p] : Prop where
  resolve : 7 ≤ p → ∀ (h : RegularSurface k X) (ω : InvertibleSheaf X),
    IsCanonical k X ω → TestDegrees k X ω (· = 0) →
    ∀ (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K]
      (_base : Frobenius.HeightOne p (algebraMap k K)),
      p ^ 2 ≤ Module.finrank k K →
      (let _ := h.integral; ¬ _root_.IsReduced (K ⊗[k] X.functionField)) →
      ResolveCanonical ω (h.normalizedChange K (Spec.algebraMap k K)) p
  finite : NumericalFiniteness k X
  classify : ClassificationHypothesis k X p

/-- The finite witness argument on the trivial branch uses only resolutions
of the normalized changes witnessing nonreducedness of this surface. -/
theorem RegularSurface.reduced_of_resolved_changes (h : RegularSurface k X) (hp : 7 ≤ p)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω) (zero : TestDegrees k X ω (· = 0))
    (resolve : ∀ (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K],
      Frobenius.HeightOne p (algebraMap k K) → p ^ 2 ≤ Module.finrank k K →
      (let _ := h.integral; ¬ _root_.IsReduced (K ⊗[k] X.functionField)) →
      ResolveCanonical ω (h.normalizedChange K (Spec.algebraMap k K)) p) :
    GeometricallyReduced (X ↘ Spec (.of k)) := by
  by_contra bad
  have := h.integral
  have hp' : 1 < p := by omega
  obtain ⟨K, field, alg, fin, base, nr⟩ := Canonical.finite_obstruction hp' bad
  have degree := obstruction_degree hp' h base nr
  obtain ⟨l, field', g, ⟨A⟩, geom⟩ := resolve K base degree nr
  obtain ⟨cartier, D, M, F, Q, dual, mov, ne, fixed, eq, pull⟩ :=
    Canonical.canonical_model h can hp' base (h.normalizedChange K (Spec.algebraMap k K)) nr
  let N := h.normalizedChange K (Spec.algebraMap k K)
  have := N.normal
  have := N.integral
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
  have multiples : Exceptional.CartierMultiples N.Y := by
    intro a
    obtain ⟨P, coeff, _⟩ := cartier (Finsupp.single a 1)
    exact ⟨p, P, by omega, coeff⟩
  obtain ⟨_, resolved⟩ := A.resolved h π zero Q pull multiples
    (fun _ ↦ Canonical.nonzero_member K mov.1 ne) fixed.1 eq fun B min ↦
    geom B min cartier D M F Q dual mov ne fixed eq pull
  exact resolved.exclude hp rfl

theorem regularCase_of_resolutions [CharP k p] (inputs : ResolutionInputs k X p) :
    RegularCase k X p := by
  apply regularCase_of_branches k X p RegularSurface.irreducible
  · intro hp h ω can zero
    exact h.reduced_of_resolved_changes hp can zero (inputs.resolve hp h ω can zero)
  exact inputs.classify.reduced inputs.finite

end Surfaces.Red
