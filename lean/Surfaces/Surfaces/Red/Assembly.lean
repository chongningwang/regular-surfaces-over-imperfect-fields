/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.Lift
public import Surfaces.Red.Models.Bounds.SmallRank
public import Surfaces.Red.Canonical.FiniteMap

/-! # Reduction of Theorem 1.2 to resolution, finiteness and terminal geometry -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface
open scoped TensorProduct

universe u

variable {k : Type u} [Field k] {X Z : Scheme.{u}} [X.Over (Spec (.of k))] {p : ℕ}

/-- A single model over the original field with either of the two outcomes of §5. -/
@[expose] def BirationalAlternative (h : RegularSurface k X) (p : ℕ) [ExpChar k p] : Prop :=
  let _ := h.integral
  ∃ B : Model k, Nonempty (X.functionField ≃ₐ[k] B.X.functionField) ∧
    (IsNormalScheme (pullback (B.X ↘ Spec (.of k)) (frobeniusBase k p)) ∨
      (0 ≤ B.square ∧ Nonempty (SectionRuling B p)))

/-- The nontrivial branch uses only the specified model and birational invariance. -/
theorem BirationalAlternative.reduced [ExpChar k p] {h : RegularSurface k X}
    (model : BirationalAlternative h p)
    (hp : 7 ≤ p) : GeometricallyReduced (X ↘ Spec (.of k)) := by
  have := h.integral
  obtain ⟨B, ⟨e⟩, normal | ⟨nn, ⟨ruling⟩⟩⟩ := model
  · apply (reduced_birational e).mpr
    rw [frobenius_test (show 1 < p by omega)]
    infer_instance
  · exact (reduced_birational e).mpr (ruling.reduced (by omega) nn)

namespace Model

/-- The section and reducible fiber on the resolution in the curve alternative of §4. -/
inductive SectionFiber (A : Model k) (σ : A.X ⟶ Z)
    (m : SchemeWeilDivisor Z → LineBundleClass Z) (p : ℕ) : Prop
  | mk {ι α : Type u} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
      (R : Resolution A.regular p ι σ m) (canonical : R.K = A.K) (S : R.Support α)
      (fiber : ∀ i, i ≠ R.o →
        ((prime (R.e i)).subschemeι ⁻¹' (prime (R.e R.o)).support).Nonempty →
          Nonempty R.Reducible)

/-- Resolution and the terminal classification are separate from the
numerical relation and the construction of the contraction sequence. -/
def Resolved (K M F Q : SchemeWeilDivisor Z) (L : LineBundleClass Z)
    (m : SchemeWeilDivisor Z → LineBundleClass Z) (p : ℕ) : Prop :=
  ∃ (l : Type u) (_ : Field l) (A : Model l) (σ : A.X ⟶ Z), IsModification σ ∧
    Nonempty (A.Lift σ K M F Q L) ∧ Module.Finite ℤ (LinearMap.range A.regular.pairing) ∧
    ∀ B, A.Reaches B → B.Terminal → B.Point ∨ A.SectionFiber σ m p

theorem Resolved.of_lift {K M F Q : SchemeWeilDivisor Z} {L : LineBundleClass Z}
    {m : SchemeWeilDivisor Z → LineBundleClass Z} (A : Model k) (σ : A.X ⟶ Z)
    [IsModification σ] (lift : Nonempty (A.Lift σ K M F Q L))
    (fin : Module.Finite ℤ (LinearMap.range A.regular.pairing))
    (ends : ∀ B, A.Reaches B → B.Terminal → B.Point ∨ A.SectionFiber σ m p) :
    Resolved K M F Q L m p :=
  ⟨k, inferInstance, A, σ, inferInstance, lift, fin, ends⟩

theorem Resolved.exclude {K M F Q : SchemeWeilDivisor Z} {L : LineBundleClass Z}
    {m : SchemeWeilDivisor Z → LineBundleClass Z} (data : Resolved K M F Q L m p)
    (hp : 7 ≤ p) (eq : Q = K + (p - 1) • (M + F)) : False := by
  obtain ⟨l, field, A, σ, _, ⟨T⟩, fin, classify⟩ := data
  obtain ⟨B, reach, stop, _⟩ := A.terminate _ (A.rank_bound fin)
  rcases classify B reach stop with pt | curve
  · exact exclude_point hp (transport reach (T.correction eq)) pt
  cases curve with
  | mk R _ S fiber => exact R.exclude hp S fiber

variable [ExpChar k p]

/-- Inputs at the end of the run in the nontrivial branch, restricted to
models reachable from this particular starting surface. -/
def Endpoints (A : Model k) (p : ℕ) [ExpChar k p] : Prop :=
  ∀ B, A.Reaches B → B.Terminal → B.AntiNef → (B = A ∨ 0 < B.square) →
    IsNormalScheme (pullback (B.X ↘ Spec (.of k)) (frobeniusBase k p)) ∨
      Nonempty (SectionRuling B p)

/-- Run the contractions once and retain just the model needed by §5. -/
theorem Endpoints.alternative {A : Model k} (ends : A.Endpoints p)
    (fin : Module.Finite ℤ (LinearMap.range A.regular.pairing))
    (nef : A.AntiNef) (nn : 0 ≤ A.square) : BirationalAlternative A.regular p := by
  obtain ⟨B, reach, stop, equiv, squares⟩ := A.terminate _ (A.rank_bound fin)
  obtain ⟨anti, inc⟩ := run_nef reach nef
  refine ⟨B, equiv, ?_⟩
  exact (ends B reach stop anti (inc.imp_right (lt_of_le_of_lt nn))).imp_right
    fun r ↦ ⟨nn.trans squares.le, r⟩

theorem Endpoints.reduced {A : Model k} (hp : 7 ≤ p) (ends : A.Endpoints p)
    (fin : Module.Finite ℤ (LinearMap.range A.regular.pairing))
    (nef : A.AntiNef) (nn : 0 ≤ A.square) :
    GeometricallyReduced (A.X ↘ Spec (.of k)) :=
  (ends.alternative fin nef nn).reduced hp

end Model

variable [ExpChar k p]

/-- Geometry still needed on a finite normalized change. The Cartier relation
itself is supplied by the finite model theorem. -/
def ResolveChange (h : RegularSurface k X) (ω : InvertibleSheaf X) {K : Type u}
    [Field K] [Algebra k K] (base : Frobenius.HeightOne p (algebraMap k K))
    (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k))) : Prop :=
  let _ := h.integral
  let _ := N.integral
  let _ := N.proper
  let _ := isNoetherian_of_finiteType
    (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K))
  let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
  let _ : IsDominant f := (Frobenius.extension_height h base N).1
  let _ := f.functionFieldMap.hom.toAlgebra
  let L := LineBundleClass.pullback f (LineBundleClass.mk ω)
  ∀ (cartier : ∀ B : SchemeWeilDivisor N.Y, ∃! C : Scheme.CartierDivisor N.Y,
      C.toWeilDivisor = p • B)
    (D : SchemeWeilDivisor N.Y) (P Q : Scheme.CartierDivisor N.Y)
    (M F : SchemeWeilDivisor N.Y), Canonical.FiniteDuality X.functionField D →
    P.toLineBundleClass = L → Canonical.Movable M → M ≠ 0 → Canonical.Fixed (M + F) F →
    Q.toWeilDivisor = D + P.toWeilDivisor + (p - 1) • (M + F) → Q.toLineBundleClass = L →
    Model.Resolved (D + P.toWeilDivisor) M F Q.toWeilDivisor L
      (fun B ↦ (cartier B).exists.choose.toLineBundleClass) p

/-- Finite generation of numerical divisor classes on the starting surface. -/
abbrev NumericalFiniteness (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] : Prop :=
  ∀ h : RegularSurface k X, Module.Finite ℤ (LinearMap.range h.pairing)

/-- Terminal models in the nontrivial branch of §5 satisfy the alternatives
of `Model.Endpoints`, using the ruling geometry of §3. -/
abbrev ClassificationHypothesis (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] (p : ℕ) [ExpChar k p] : Prop :=
  7 ≤ p → ∀ (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω), TestDegrees k X ω (· ≤ 0) → ¬ TestDegrees k X ω (· = 0) →
    ∀ (D : SchemeWeilDivisor X) (rep : h.line D = LineBundleClass.mk ω),
      Model.Endpoints ⟨X, inferInstance, h, D, h.serreTheory can rep⟩ p

/-- The stronger endpoint hypothesis supplies the model by termination over k. -/
theorem ClassificationHypothesis.alternative (classify : ClassificationHypothesis k X p)
    (hp : 7 ≤ p) (h : RegularSurface k X) (finite : Module.Finite ℤ h.pairing.range)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0))
    (nz : ¬ TestDegrees k X ω (· = 0)) : BirationalAlternative h p := by
  obtain ⟨D, rep⟩ := h.line_surjective (LineBundleClass.mk ω)
  have serre := h.serreTheory can rep
  exact (classify hp h ω can nef nz D rep).alternative finite
    (Model.antiNef_of_degrees rep nef)
    (h.square_nonneg_of_serre serre.bounds serre.dual rep nef)

/-- The nontrivial branch of §5 is independent of the chosen resolution argument. -/
theorem ClassificationHypothesis.reduced (classify : ClassificationHypothesis k X p)
    (finite : NumericalFiniteness k X) (hp : 7 ≤ p) (h : RegularSurface k X)
    (ω : InvertibleSheaf X) (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0))
    (nz : ¬ TestDegrees k X ω (· = 0)) : GeometricallyReduced (X ↘ Spec (.of k)) :=
  (classify.alternative hp h (finite h) can nef nz).reduced hp

/-- No sequence of contractions, intersection identities on the ruling,
or finite-duality divisor is requested as an input. -/
structure ModelInputs (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) [ExpChar k p] : Prop where
  resolve : 7 ≤ p → ∀ (h : RegularSurface k X) (ω : InvertibleSheaf X),
    IsCanonical k X ω → TestDegrees k X ω (· = 0) →
    ∀ (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K]
      (base : Frobenius.HeightOne p (algebraMap k K)),
      p ^ 2 ≤ Module.finrank k K →
      (let _ := h.integral; ¬ _root_.IsReduced (K ⊗[k] X.functionField)) →
      ResolveChange h ω base (h.normalizedChange K (Spec.algebraMap k K))
  finite : NumericalFiniteness k X
  classify : ClassificationHypothesis k X p

theorem regularCase_of_models [CharP k p] (inputs : ModelInputs k X p) :
    RegularCase k X p := by
  apply regularCase_of_branches k X p RegularSurface.irreducible
  · intro hp h ω can zero
    by_contra bad
    have := h.integral
    have hp' : 1 < p := by omega
    obtain ⟨K, field, alg, fin, base, nr⟩ := Canonical.finite_obstruction hp' bad
    have degree := obstruction_degree hp' h base nr
    have data := Canonical.corrected_model h ω hp' base
      (h.normalizedChange K (Spec.algebraMap k K)) nr
    obtain ⟨cartier, D, P, Q, M, F, dual, rep, mov, ne, fixed, eq, pull⟩ := data
    have resolved := inputs.resolve hp h ω can zero K base degree nr cartier D P Q M F
      dual rep mov ne fixed eq pull
    exact resolved.exclude hp eq
  exact inputs.classify.reduced inputs.finite

end Surfaces.Red
