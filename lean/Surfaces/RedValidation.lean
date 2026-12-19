/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import Surfaces
import Lean.Util.CollectAxioms

/-! # Validation of the statement and assumptions of Red, Theorem 1.2

This file depends on the public proof. None of the results below is used to prove it.
-/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules
open scoped TensorProduct

namespace Surfaces.Red.Validation

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {ω η : InvertibleSheaf X} {p : ℕ}

/-- The two traces give mutually inverse maps between canonical modules. -/
theorem canonical_iso (hω : IsCanonical k X ω) (hη : IsCanonical k X η) :
    Nonempty (ω.obj ≅ η.obj) := by
  obtain ⟨t, ht⟩ := hω
  obtain ⟨s, hs⟩ := hη
  obtain ⟨f, hf⟩ := (hs ω.obj inferInstance).surjective t
  obtain ⟨g, hg⟩ := (ht η.obj inferInstance).surjective s
  change s.comp (cohomologyMapBaseLinear k X f 2) = t at hf
  change t.comp (cohomologyMapBaseLinear k X g 2) = s at hg
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply (ht ω.obj inferInstance).injective
    simp only [cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc, hg, hf,
      cohomologyMapBaseLinear_id, LinearMap.comp_id]
  · apply (hs η.obj inferInstance).injective
    simp only [cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc, hf, hg,
      cohomologyMapBaseLinear_id, LinearMap.comp_id]

/-- In particular, varying the trace or the canonical bundle cannot switch branches. -/
theorem canonical_tests (hω : IsCanonical k X ω) (hη : IsCanonical k X η)
    {test : ℤ → Prop} (d : TestDegrees k X ω test) : TestDegrees k X η test := by
  obtain ⟨e⟩ := canonical_iso hω hη
  intro C _ _ i _ compat dim
  rw [← eulerCharBelow_congr k ((Scheme.Modules.pullback i).mapIso e) 2]
  exact d C i compat dim

/-- A single witness of a canonical bundle satisfying the sign test suffices. -/
theorem regularCase_iff [CharP k p] :
    RegularCase k X p ↔
      (7 ≤ p → RegularSurface k X →
        (∃ L : InvertibleSheaf X, IsCanonical k X L ∧ TestDegrees k X L (· ≤ 0)) →
        GeometricallyIntegral (X ↘ Spec (.of k))) := by
  constructor
  · rintro h hp reg ⟨L, can, nef⟩
    exact h hp reg L can nef
  · intro h hp reg L can nef
    exact h hp reg ⟨L, can, nef⟩

/-- The extra typeclass in the conditional theorem follows at the paper's bound. -/
theorem expChar_of_bound (k : Type u) [Field k] [CharP k p] (hp : 7 ≤ p) : ExpChar k p :=
  ExpChar.prime ((CharP.char_is_prime_or_zero k p).resolve_right (by omega))

/-- The numerically trivial branch of the target, with no resolution assumptions. -/
def TrivialBranch (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) : Prop :=
  7 ≤ p → RegularSurface k X → ∀ L : InvertibleSheaf X, IsCanonical k X L →
    TestDegrees k X L (· = 0) → GeometricallyIntegral (X ↘ Spec (.of k))

variable [ExpChar k p]

/-- Geometric integrality rules out the very witness that triggers the resolution input. -/
theorem resolution_of_trivial (trivial : TrivialBranch k X p) : ResolutionHypothesis k X p := by
  intro hp h L can zero K field alg finite height degree bad
  have := h.integral
  have := reduced_functionField (h.integral_iff_reduced.mp (trivial hp h L can zero))
  have := TauCeti.isReduced_tensorProduct_of_isGeometricallyReduced
    (k := k) (K := X.functionField) K
  let e := Algebra.TensorProduct.comm k K X.functionField
  exact (bad (isReduced_of_injective e e.injective)).elim

/-- Numerical finiteness suffices for the converse. Classification is vacuous on this branch. -/
theorem resolution_iff_trivial [CharP k p] (finite : NumericalFiniteness k X) :
    ResolutionHypothesis k X p ↔ TrivialBranch k X p := by
  refine ⟨?_, resolution_of_trivial⟩
  intro resolve hp h L can zero
  have classify : ClassificationHypothesis k X p := by
    intro _ _ M can' _ nz
    exact (nz (canonical_tests can can' zero)).elim
  have inputs : ResolutionInputs k X p := by
    refine ⟨?_, finite, classify⟩
    intro seven reg M dual deg K field alg fin height dim bad
    apply resolve seven reg M dual deg K height dim bad
    intro l field' base A
    exact reg.finite_witness_resolution (finite reg) height _ A
  apply regularCase_of_resolutions inputs hp h L can
  intro C _ _ i _ compat dim
  exact (zero C i compat dim).le

/-- On a surface with numerically nontrivial canonical bundle the resolution input is automatic. -/
theorem resolution_of_nontrivial (can : IsCanonical k X ω)
    (nz : ¬ TestDegrees k X ω (· = 0)) : ResolutionHypothesis k X p := by
  apply resolution_of_trivial
  intro _ _ L can' zero
  exact (nz (canonical_tests can' can zero)).elim

omit [ExpChar k p] in
/-- The curve alternative carries enough data for the characteristic-five contradiction. -/
theorem no_section_fiber (hp : 7 ≤ p) (A : Model k) {Z : Scheme.{u}} (σ : A.X ⟶ Z)
    (m : SchemeWeilDivisor Z → LineBundleClass Z) : ¬ A.SectionFiber σ m p := by
  rintro ⟨R, _, S, fiber⟩
  exact R.exclude hp S fiber

omit [ExpChar k p] in
/-- In the relevant degree range the curve input is equivalent to reducedness of the base. -/
theorem curve_formula_iff (hp : 5 ≤ p) {C : Scheme.{u}} (f : C ⟶ Spec (.of k))
    {d : ℤ} (hd : d ≤ 0) : CurveFormula p f d ↔ GeometricallyReduced f :=
  ⟨fun h ↦ h.reduced hp hd, fun h bad ↦ (bad h).elim⟩

/-- One birational model suffices on the nontrivial branch. -/
def OneModel (h : RegularSurface k X) (p : ℕ) [ExpChar k p] : Prop :=
  let _ := h.integral
  ∃ B : Model k, Nonempty (X.functionField ≃ₐ[k] B.X.functionField) ∧
    (IsNormalScheme (Limits.pullback (B.X ↘ Spec (.of k)) (frobeniusBase k p)) ∨
      (0 ≤ B.square ∧ Nonempty (SectionRuling B p)))

theorem one_model_reduced (hp : 7 ≤ p) {h : RegularSurface k X} (good : OneModel h p) :
    GeometricallyReduced (X ↘ Spec (.of k)) := by
  have := h.integral
  obtain ⟨B, ⟨e⟩, outcome⟩ := good
  apply (reduced_birational e).mpr
  rcases outcome with normal | ⟨nn, ⟨ruling⟩⟩
  · rw [frobenius_test (show 1 < p by omega)]
    infer_instance
  · exact ruling.reduced (by omega) nn

/-- The original classification gives the single model by termination. -/
theorem one_model_of_classification (finite : NumericalFiniteness k X)
    (classify : ClassificationHypothesis k X p) (hp : 7 ≤ p) (h : RegularSurface k X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0))
    (nz : ¬ TestDegrees k X ω (· = 0)) : OneModel h p := by
  obtain ⟨D, rep⟩ := h.line_surjective (LineBundleClass.mk ω)
  have serre := h.serreTheory can rep
  let A : Model k := ⟨X, inferInstance, h, D, serre⟩
  have ends : A.Endpoints p := classify hp h ω can nef nz D rep
  have nn : 0 ≤ A.square := h.square_nonneg_of_serre serre.bounds serre.dual rep nef
  obtain ⟨B, reach, stop, equiv, squares⟩ := A.terminate _ (A.rank_bound (finite h))
  obtain ⟨anti, inc⟩ := Model.run_nef reach (Model.antiNef_of_degrees rep nef)
  refine ⟨B, equiv, ?_⟩
  exact (ends B reach stop anti (inc.imp_right (lt_of_le_of_lt nn))).imp_right
    fun r ↦ ⟨nn.trans squares.le, r⟩

/-- A sufficient variant with numerical finiteness and just one model on the other branch. -/
theorem regularCase_of_one_model [CharP k p] (finite : NumericalFiniteness k X)
    (resolve : ResolutionHypothesis k X p)
    (one : 7 ≤ p → ∀ (h : RegularSurface k X) (L : InvertibleSheaf X),
      IsCanonical k X L → TestDegrees k X L (· ≤ 0) → ¬ TestDegrees k X L (· = 0) →
      OneModel h p) : RegularCase k X p := by
  intro hp h L can nef
  by_cases zero : TestDegrees k X L (· = 0)
  · exact (resolution_iff_trivial finite).mp resolve hp h L can zero
  exact h.integral_iff_reduced.mpr (one_model_reduced hp (one hp h L can nef zero))

/-- On the numerically trivial branch the full package is exactly finiteness plus the goal. -/
theorem main_iff_on_trivial [CharP k p] (hp : 7 ≤ p) (h : RegularSurface k X)
    (can : IsCanonical k X ω) (zero : TestDegrees k X ω (· = 0)) :
    MainHypotheses k X p ↔ ClassGroupFiniteness k ∧ GeometricallyIntegral (X ↘ Spec (.of k)) := by
  constructor
  · intro H
    refine ⟨H.finiteness, regularCase_conditional H hp h ω can ?_⟩
    intro C _ _ i _ compat dim
    exact (zero C i compat dim).le
  · rintro ⟨finite, integral⟩
    refine ⟨finite, resolution_of_trivial (fun _ _ _ _ _ ↦ integral), ?_⟩
    intro _ _ L can' _ nz
    exact (nz (canonical_tests can can' zero)).elim

/-- On the other branch the two active assumptions are finiteness and classification. -/
theorem main_iff_on_nontrivial (can : IsCanonical k X ω) (nz : ¬ TestDegrees k X ω (· = 0)) :
    MainHypotheses k X p ↔ ClassGroupFiniteness k ∧ ClassificationHypothesis k X p :=
  ⟨fun H ↦ ⟨H.finiteness, H.classification⟩,
    fun ⟨fin, classify⟩ ↦ ⟨fin, resolution_of_nontrivial can nz, classify⟩⟩

/-- The construction applies without a nonreducedness hypothesis or a canonical
bundle, using only finite generation on the starting surface. -/
theorem resolve_without_obstruction [Infinite k] (G : ResolutionGeometry k p)
    (finite : NumericalFiniteness k X) (h : RegularSurface k X)
    (zero : TestDegrees k X ω (· = 0))
    (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K]
    (height : Frobenius.HeightOne p (algebraMap k K)) :
    ResolveCanonical ω (h.normalizedChange K (Spec.algebraMap k K)) p := by
  apply G.resolve_change h ω zero K height
  intro l field base A
  exact h.finite_witness_resolution (finite h) height _ A

/-- In particular the same hypotheses produce an actual desingularization on
the identity change. There is no failure of reducedness at this change. -/
theorem identity_resolution (G : ResolutionGeometry k p) (h : RegularSurface k X) :
    ∃ (l : Type u) (_ : Field l)
      (base : (h.normalizedChange k (Spec.algebraMap k k)).Y ⟶ Spec (.of l)),
      Nonempty (Desingularization base) :=
  G.existence X h k (fun x ↦ ⟨x ^ p, rfl⟩)

/-- Combine the two independent refinements of the original three inputs. -/
theorem regularCase_of_separate_inputs [CharP k p] (finite : NumericalFiniteness k X)
    (geometry : ResolutionGeometry k p)
    (one : 7 ≤ p → ∀ (h : RegularSurface k X) (L : InvertibleSheaf X),
      IsCanonical k X L → TestDegrees k X L (· ≤ 0) → ¬ TestDegrees k X L (· = 0) →
      OneModel h p) : RegularCase k X p :=
  regularCase_of_one_model finite geometry.resolve one

omit [ExpChar k p] in
/-- The numerical conclusions precede all assumptions about the section,
the constant field or parity of the chosen fiber degree. -/
theorem horizontal_before_section {h : RegularSurface k X} {ι : Type u}
    [Fintype ι] [DecidableEq ι] {R : ExceptionalData h p ι}
    (D : FiberDegrees R) (hp : 5 ≤ p) :
    R.m R.o = 2 ∧ D.degree R.o = 1 ∧ h.pairing R.F R.V = 0 ∧
      D.outside = 0 ∧ ∀ i, i ≠ R.o → row h (R.e i) R.F = 0 := by
  obtain ⟨_, two, one, out, _⟩ := D.horizontal hp
  refine ⟨two, one, D.residual_zero hp, out, fun i ne ↦ ?_⟩
  rw [D.sectionF hp i, ite_eq_right ne]

omit [ExpChar k p] in
/-- The old representatives suffice for all three new local equations. -/
theorem global_to_local {h : RegularSurface k X} {ι : Type u} [Fintype ι] [DecidableEq ι]
    {Z : Scheme.{u}} {σ : X ⟶ Z} {m : SchemeWeilDivisor Z → LineBundleClass Z}
    (R : Resolution h p ι σ m) (i : ι) :
    row h (R.e i) (p • R.F + exceptional R.e R.c) = 0 ∧
    row h (R.e i) (p • R.V + exceptional R.e R.d) = 0 ∧
    row h (R.e i) (p • R.K + exceptional R.e R.a) = 0 :=
  ⟨R.numerical.orthogonalF i, R.numerical.orthogonalV i, R.numerical.orthogonalK i⟩

/-- The local version also works under the restricted finiteness and model inputs. -/
theorem regularCase_of_local_inputs [CharP k p] (finite : NumericalFiniteness k X)
    (geometry : IntersectionGeometry k p)
    (one : 7 ≤ p → ∀ (h : RegularSurface k X) (L : InvertibleSheaf X),
      IsCanonical k X L → TestDegrees k X L (· ≤ 0) → ¬ TestDegrees k X L (· = 0) →
      OneModel h p) : RegularCase k X p :=
  regularCase_of_one_model finite geometry.resolve one

open RegularSurface in
omit [ExpChar k p] in
/-- For fixed degree data, making the three geometric conclusions conditional
on their computed degrees leaves their joint logical strength unchanged. -/
theorem section_criteria_iff {h : RegularSurface k X} {ι : Type u}
    [Fintype ι] [DecidableEq ι] {R : ExceptionalData h p ι} (D : FiberDegrees R)
    (hp : 5 ≤ p) {C : Scheme.{u}} (f : X ⟶ C) :
    let iso := IsIso ((prime (R.e R.o)).subschemeι ≫ f)
    ((D.degree R.o = 1 → iso) ∧ (iso → weight k (R.e R.o) = 1) ∧
      ∀ i, D.degree i = 0 → Contracted f (R.e i)) ↔
    (iso ∧ weight k (R.e R.o) = 1 ∧ ∀ i, i ≠ R.o → Contracted f (R.e i)) := by
  intro iso
  constructor
  · rintro ⟨one, constants, vertical⟩
    have sectionIso := one (D.horizontal hp).degree_one
    exact ⟨sectionIso, constants sectionIso, fun i ne ↦ vertical i (D.vertical hp i ne)⟩
  · rintro ⟨sectionIso, constants, vertical⟩
    refine ⟨fun _ ↦ sectionIso, fun _ ↦ constants, fun i zero ↦ vertical i ?_⟩
    rintro rfl
    exact D.dominates.ne' zero

open RegularSurface LineBundleClass in
omit [ExpChar k p] in
/-- Even with the original abstract degrees, a numerical comparison on the
indexed primes suffices to recover all three geometric conclusions. This
test needs neither parity nor the global boundary or support data. -/
theorem section_of_fiber_test {A B : Model k} (r : Model.CurveRuling A B)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {R : ExceptionalData A.regular p ι}
    (D : FiberDegrees R) (hp : 5 ≤ p) (L : LineBundleClass r.C)
    (deg : let _ : r.C.Over (Spec (.of k)) := ⟨r.base⟩
           eulerDegree k L = R.b)
    (agree : ∀ i, let _ := curveOver k (R.e i)
      row A.regular (R.e i) R.F = intersectionNumber k (r.onPrime (R.e i)) L) :
    IsIso (r.onPrime (R.e R.o)) ∧ weight k (R.e R.o) = 1 ∧
      ∀ i, i ≠ R.o → Contracted r.f (R.e i) := by
  have actual (i : ι) : r.degree (R.e i) = D.degree i := by
    have eq := (r.intersection_of_base R L deg agree i).symm.trans (D.intersection i)
    exact Nat.eq_of_mul_eq_mul_left D.base (Nat.cast_injective (R := ℤ) eq)
  have iso := (r.isIso_iff_degree_one _).mpr ((actual R.o).trans (D.horizontal hp).degree_one)
  exact ⟨iso, r.weight_of_isIso _ iso,
    fun i ne ↦ r.contracted_of_degree_zero _ ((actual i).trans (D.vertical hp i ne))⟩

/-- The refined ruling input also suffices with numerical finiteness and one
terminal model in the nontrivial branch. -/
theorem regularCase_of_fiber_inputs [CharP k p] (finite : NumericalFiniteness k X)
    (geometry : FiberGeometry k p)
    (one : 7 ≤ p → ∀ (h : RegularSurface k X) (L : InvertibleSheaf X),
      IsCanonical k X L → TestDegrees k X L (· ≤ 0) → ¬ TestDegrees k X L (· = 0) →
      OneModel h p) : RegularCase k X p :=
  regularCase_of_local_inputs finite geometry.intersections one

/-- The field step works on any locally finite type scheme over a finite
extension, independently of the ruling and its intersection data. -/
theorem closed_point_over_extension [IsSepClosed k] (hp : p ≠ 2)
    {l : Type u} [Field l] [Algebra k l] [FiniteDimensional k l]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of l)) [LocallyOfFiniteType f]
    {x : C} (hx : IsClosed {x}) :
    (∃ n : ℕ, f.residueDegree x = p ^ n) ∧ f.residueDegree x % 2 = 1 := by
  have : IsSepClosed l := Algebra.IsAlgebraic.isSepClosed (F := k)
  have := expChar_of_injective_algebraMap (algebraMap k l).injective p
  exact ⟨residueDegree_eq_pow p f hx, Nat.odd_iff.mp (residueDegree_odd hp f hx)⟩

/-- Combine the closed fiber input with the two narrower assumptions. -/
theorem regularCase_of_closed_fiber_inputs [CharP k p] [IsSepClosed k]
    (finite : NumericalFiniteness k X) (geometry : ClosedFiberGeometry k p)
    (one : 7 ≤ p → ∀ (h : RegularSurface k X) (L : InvertibleSheaf X),
      IsCanonical k X L → TestDegrees k X L (· ≤ 0) → ¬ TestDegrees k X L (· = 0) →
      OneModel h p) : RegularCase k X p := by
  intro hp
  exact regularCase_of_fiber_inputs finite (geometry.toFiberGeometry (by omega)) one hp

omit [ExpChar k p] in
/-- With the downstairs trace fixed, existence on the extension is exactly
canonicity of the pulled-back invertible sheaf. -/
theorem canonical_existence_iff_pullback (h : RegularSurface k X) (can : IsCanonical k X ω)
    (K : Type u) [Field K] [Algebra k K] [Algebra.IsSeparable k K] :
    CanonicalExistence K (scalarExtension k X K) ↔
      IsCanonical K (scalarExtension k X K)
        ((InvertibleSheaf.pullback (scalarProjection k X K)).obj ω) := by
  refine ⟨fun existence ↦ ?_, fun dual _ ↦ ⟨_, dual⟩⟩
  have r := h.separable_extension K
  obtain ⟨η, dual⟩ := existence r
  have eq := h.canonical_class_extension r can dual
  rw [LineBundleClass.pullback_mk] at eq
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp eq
  exact Canonical.TopDual.iso dual e.symm

/-- A second assembly needs numerical finiteness only on the extended
surface and a single model on the original nontrivial branch. -/
theorem regularCase_of_separable_inputs [CharP k p] (K : Type u) [Field K] [Algebra k K]
    [IsSepClosure k K] [ExpChar K p] (finite : NumericalFiniteness K (scalarExtension k X K))
    (geometry : ClosedFiberGeometry K p)
    (canonical : CanonicalExistence K (scalarExtension k X K))
    (one : 7 ≤ p → ∀ (h : RegularSurface k X) (L : InvertibleSheaf X),
      IsCanonical k X L → TestDegrees k X L (· ≤ 0) → ¬ TestDegrees k X L (· = 0) →
      OneModel h p) : RegularCase k X p := by
  have : IsSepClosed K := IsSepClosure.sep_closed k
  have := charP_of_injective_algebraMap (algebraMap k K).injective p
  apply regularCase_of_branches k X p RegularSurface.irreducible
  · intro hp h L can zero
    apply h.reduced_of_separable hp can zero canonical
    intro r η dual test
    have resolve : ResolutionHypothesis K (scalarExtension k X K) p :=
      (geometry.toFiberGeometry (by omega)).intersections.resolve
    exact r.integral_iff_reduced.mp
      ((resolution_iff_trivial finite).mp resolve hp r η dual test)
  exact fun hp h L can nef nz ↦ one_model_reduced hp (one hp h L can nef nz)

omit [ExpChar k p] in
/-- On a fixed smooth ruled model with a section and nonpositive base degree,
the curve formula carries exactly the surface conclusion. The hypotheses do
not include a SectionRuling, which would already contain the formula. -/
theorem curve_formula_iff_integral (hp : 5 ≤ p) (h : RegularSurface k X)
    (B : Model k) (e : let _ := h.integral; X.functionField ≃ₐ[k] B.X.functionField)
    {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) (g : B.X ⟶ C) [Smooth g]
    (s : C ⟶ B.X) (section_eq : s ≫ g = 𝟙 C) (comm : g ≫ f = B.X ↘ Spec (.of k))
    {d : ℤ} (hd : d ≤ 0) :
    CurveFormula p f d ↔ GeometricallyIntegral (X ↘ Spec (.of k)) := by
  have := h.integral
  rw [curve_formula_iff hp f hd, h.integral_iff_reduced, reduced_birational e, ← comm]
  refine ⟨fun _ ↦ reduced_smooth g f, fun reduced ↦ ?_⟩
  have : Surjective g := ⟨fun c ↦ ⟨s c, by rw [← Scheme.Hom.comp_apply, section_eq]; rfl⟩⟩
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  let u := Spec.algebraMap k L
  have : IsReduced (Limits.pullback (g ≫ f) u) := inferInstance
  have := isReduced_of_isOpenImmersion (Limits.pullbackRightPullbackFstIso f u g).hom
  exact reduced_descent (Limits.pullback.snd g (Limits.pullback.fst f u))

variable {K : Type u} [Field K] [Algebra k K] [ExpChar K p]

/-- On the trivial branch the model field follows from uniqueness of the
canonical tests. The other three fields remain explicit geometric premises. -/
theorem separable_iff_on_trivial (can : IsCanonical k X ω) (zero : TestDegrees k X ω (· = 0)) :
    SeparableHypotheses k X p K ↔ NumericalFiniteness K (scalarExtension k X K) ∧
      CanonicalExistence K (scalarExtension k X K) ∧ ClosedFiberGeometry K p := by
  refine ⟨fun H ↦ ⟨H.numerical, H.canonical, H.geometry⟩, ?_⟩
  rintro ⟨finite, canonical, geometry⟩
  refine ⟨finite, canonical, geometry, ?_⟩
  intro _ _ _ dual _ nz
  exact (nz (canonical_tests can dual zero)).elim

/-- The nontrivial branch asks for exactly one model on the given surface.
The validation definition of OneModel is independent of the public proof. -/
theorem separable_iff_on_nontrivial (hp : 7 ≤ p) (h : RegularSurface k X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0))
    (nz : ¬ TestDegrees k X ω (· = 0)) :
    SeparableHypotheses k X p K ↔ NumericalFiniteness K (scalarExtension k X K) ∧
      CanonicalExistence K (scalarExtension k X K) ∧ ClosedFiberGeometry K p ∧ OneModel h p := by
  refine ⟨fun H ↦ ⟨H.numerical, H.canonical, H.geometry, H.model hp h ω can nef nz⟩, ?_⟩
  rintro ⟨finite, canonical, geometry, model⟩
  exact ⟨finite, canonical, geometry, fun _ _ _ _ _ _ ↦ model⟩

/-- Recover the consolidated statement from the independent validation route. -/
theorem separable_crosscheck [CharP k p] [IsSepClosure k K] (H : SeparableHypotheses k X p K) :
    RegularCase k X p :=
  regularCase_of_separable_inputs K H.numerical H.geometry H.canonical H.model

/-- The curve consequence used in §3, independent of any surface or ruling. -/
theorem positive_canonical_degree [X.IsCurveOver k] [IsNormalScheme X] (hp : 5 ≤ p)
    (constants : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X))
    (can : TraceDuality k X 1 ω.obj) (bad : ¬ GeometricallyReduced (X ↘ Spec (.of k))) :
    0 < ω.eulerDegree k := by
  rw [can.curve_degree]
  exact lt_of_not_ge fun hd ↦
    bad ((CurveFormula.of_trace (by omega : 3 ≤ p) constants can).reduced hp hd)

/-- A ruling with a trace gives the required formula independently of the square. -/
theorem ruling_formula (hp : 3 ≤ p) {B : Model k} (R : TraceRuling B) :
    CurveFormula p ((RegularSurface.prime R.S).subschemeι ≫ (B.X ↘ Spec (.of k)))
      (2 * (curveGenus k R.S : ℤ) - 2 * weight k R.S) :=
  (R.toSectionRuling hp).formula

/-- The curve formula follows without a surface, a ruling, or a trace hypothesis. -/
theorem formula_of_ample [X.IsCurveOver k] [IsNormalScheme X] (hp : 3 ≤ p)
    (constants : Function.Bijective (baseRingToGlobalSections k X))
    {a : LineBundleClass X} (ample : a.IsAmple) :
    CurveFormula p (X ↘ Spec (.of k)) (curveCanonicalDegree k X) := by
  obtain ⟨W, can⟩ := CurveDuality.exists_trace constants ample
  exact CurveFormula.of_trace hp constants can

/-- Two classes pulled back from the curve have zero intersection. -/
theorem pullbacks_orthogonal (h : RegularSurface k X) {C : Scheme.{u}} [IsIntegral C]
    (dim : topologicalKrullDim C ≤ 1) (g : X ⟶ C) [IsProper g]
    {D E : SchemeWeilDivisor X} {L M : LineBundleClass C}
    (d : h.line D = LineBundleClass.pullback g L)
    (e : h.line E = LineBundleClass.pullback g M) : h.pairing D E = 0 := by
  obtain ⟨V, vertical, rep⟩ := h.vertical_pullback dim g L
  rw [h.pairing_congr (d.trans rep.symm)]
  exact vertical_pairing g V vertical e

/-- Forgetting the vertical representative and constructing one again
preserves the existence of a model over the original field. -/
theorem ruling_model_iff (h : RegularSurface k X) : RulingModel h p ↔ GeometricModel h p := by
  have := h.integral
  refine ⟨RulingModel.geometric, ?_⟩
  rintro ⟨B, e, alt⟩
  refine ⟨B, e, alt.imp_right ?_⟩
  rintro ⟨nn, ⟨R⟩⟩
  exact ⟨nn, ⟨⟨R.S, R.g, R.section_eq, R.smooth, R.over, R.L, R.twist⟩⟩⟩

/-- The canonical twist has square zero before imposing the model square
bound. This check only needs projective lines over the closed points. -/
theorem twist_square_zero (h : RegularSurface k X) {D : SchemeWeilDivisor X}
    (serre : h.SerreTheory D) {B : Scheme.{u}} [B.Over (Spec (.of k))]
    [B.IsCurveOver k] [IsNormalScheme B] {g : X ⟶ B} [IsProper g]
    (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k)) (fib : ProjectiveLineFibers g)
    (S : CodimensionOnePoint X) (sec : IsIso ((RegularSurface.prime S).subschemeι ≫ g)) :
    let T := D + (2 : ℕ) • Finsupp.single S 1
    h.pairing T T = 0 := by
  obtain ⟨L, rep⟩ := fib.canonical_twist h base serre S sec
  exact pullbacks_orthogonal h (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le g rep rep

/-- Vanishing of the square can be tested on any finite flat cover of positive rank. -/
theorem square_zero_iff_pullback (h : RegularSurface k X) {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] (r : RegularSurface k Y)
    (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f]
    {n : ℕ} (pos : 0 < n) (rank : ∀ x, f.finrank x = n)
    {D : SchemeWeilDivisor X} {E : SchemeWeilDivisor Y}
    (rep : r.line E = LineBundleClass.pullback f (h.line D)) :
    r.pairing E E = 0 ↔ h.pairing D D = 0 := by
  rw [h.pairing_pullback_finite_flat r f rank rep rep, mul_eq_zero,
    or_iff_right (show (n : ℤ) ≠ 0 by omega)]

/-- The same test works over unrelated fields of constants. No algebra structure
or ground-field morphism is supplied by the caller. -/
theorem square_zero_iff_pullback_over (h : RegularSurface k X) {l : Type u} [Field l]
    {Y : Scheme.{u}} [Y.Over (Spec (.of l))] (r : RegularSurface l Y)
    (f : Y ⟶ X) [IsFinite f] [Flat f] {n : ℕ} (pos : 0 < n) (rank : ∀ x, f.finrank x = n)
    {D : SchemeWeilDivisor X} {E : SchemeWeilDivisor Y}
    (rep : r.line E = LineBundleClass.pullback f (h.line D)) :
    r.pairing E E = 0 ↔ h.pairing D D = 0 := by
  have := h.proper
  obtain ⟨alg, fin, base⟩ := r.factor_base (f ≫ X ↘ Spec (.of k))
  have nz : (Module.finrank k l : ℤ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := k) (M := l)).ne'
  rw [← mul_eq_zero_iff_left nz, h.pairing_pullback_tower r f base rank rep rep,
    mul_eq_zero, or_iff_right (show (n : ℤ) ≠ 0 by omega)]

/-- Adding the relative canonical class identity to a smooth splitting square
does not change the model existence assertion. -/
theorem smooth_splitting_iff (h : RegularSurface k X) :
    SmoothSplittingModel h p ↔ SplittingModelWithExtension h p := by
  have := h.integral
  refine ⟨SmoothSplittingModel.withExtension, ?_⟩
  rintro ⟨B, e, alt⟩
  refine ⟨B, e, alt.imp_right ?_⟩
  rintro ⟨nn, l, field, ⟨R⟩⟩
  exact ⟨nn, l, field, ⟨R.geometry⟩⟩

/-- Extract an actual finite dominant cover with a section, without asking
for a surface model, projective line charts or a prescribed extension. -/
theorem conic_section (k : Type u) [Field k] {Y C : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsCurveOver k] {f : Y ⟶ C} [IsProper f] (gen : Conic.Generic f) :
    ∃ (D : Scheme.{u}) (h : D ⟶ C), IsIntegral D ∧ IsNormalScheme D ∧
      topologicalKrullDim D = 1 ∧ IsFinite h ∧ IsDominant h ∧
      ∃ s : D ⟶ Limits.pullback f h, s ≫ Limits.pullback.snd f h = 𝟙 D := by
  obtain ⟨L, field, alg, _, _, _, _, fin, dom, norm, dim, _, _, s, hs, _⟩ :=
    Conic.splitting_cover k gen
  exact ⟨_, (Conic.point C L).fromNormalization, inferInstance, norm, dim, fin, dom, s, hs.1⟩

end Surfaces.Red.Validation

-- This standalone check does not add any imports to the proof under review.
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    unless (`Surfaces.Red.Validation).isPrefixOf name do continue
    for ax in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
    if info.isTheorem then count := count + 1
  if count == 0 then throwError "No validation theorems found"
  logInfo m!"Checked {count} validation theorems, including generated declarations."

-- Follow types, bodies and constructors in the Red development. This checks
-- dependencies by name. It cannot establish logical independence of propositions.
open Lean Elab Command in
run_elab do
  let env ← getEnv
  -- Check the closed fiber fields themselves, including constants outside Red.
  let inputs := (← getConstInfo ``Surfaces.Red.ClosedRulingFiber.mk).type.getUsedConstants
  unless inputs.contains ``AlgebraicGeometry.Scheme.Hom.residueDegree do
    throwError "ClosedRulingFiber must identify the residue degree"
  for parity in #[``Odd, ``HMod.hMod, ``Nat.mod] do
    if inputs.contains parity then
      throwError "Unexpected parity expression {parity} in ClosedRulingFiber"
  let excluded := #[``Surfaces.Red.RegularCase, ``Surfaces.Red.MainHypotheses,
    ``Surfaces.Red.ResolutionHypothesis, ``Surfaces.Red.ResolveCanonical,
    ``Surfaces.Red.Desingularization.Geometry, ``Surfaces.Red.Model.Resolved,
    ``Surfaces.Red.Model.SectionFiber, ``Surfaces.Red.Resolution.Support,
    ``Surfaces.Red.Resolution.Reducible, ``Surfaces.Red.ClassificationHypothesis,
    ``AlgebraicGeometry.GeometricallyIntegral, ``AlgebraicGeometry.GeometricallyReduced,
    ``Algebra.IsGeometricallyReduced, ``Surfaces.Red.NumericalResolution.Support,
    ``Surfaces.Red.NumericalResolution.Reducible]
  let globalData := #[``Surfaces.Red.Resolution, ``Surfaces.Red.RuledSection,
    ``Surfaces.Red.HorizontalSections, ``Surfaces.Red.ResolutionGeometry]
  let beforeSection := excluded ++ globalData ++ #[``Surfaces.Red.NumericalResolution,
    ``Surfaces.Red.NumericalSection, ``Surfaces.Red.SectionData]
  let intrinsic := beforeSection ++ #[``Surfaces.Red.IntersectionGeometry,
    ``Surfaces.Red.HorizontalIntersections, ``Surfaces.Red.RulingIntersections,
    ``Surfaces.Red.FiberDegrees]
  let criteria := #[``Surfaces.Red.Model.CurveRuling.isIso_iff_degree_one,
    ``Surfaces.Red.Model.CurveRuling.weight_of_isIso,
    ``Surfaces.Red.Model.CurveRuling.contracted_of_degree_zero]
  -- The ruling proof must use the degree argument. Its inputs cannot assume the result.
  let larger := #[``Surfaces.Red.MainHypotheses, ``Surfaces.Red.ResolutionInputs,
    ``Surfaces.Red.ResolutionHypothesis, ``Surfaces.Red.Model.Endpoints,
    ``Surfaces.Red.ClassificationHypothesis, ``Surfaces.Red.ClassGroupFiniteness,
    ``Surfaces.Red.Kummer.SeparableClasses, ``Surfaces.Red.GeometricSquares]
  let branches := #[``Surfaces.Red.ClosedFiberGeometry.reduced_over_base,
    ``Surfaces.Red.BirationalAlternative.reduced]
  let curveProof := #[``Surfaces.Red.Canonical.finite_obstruction,
    ``Surfaces.Red.Canonical.normalized_correction, ``Surfaces.Red.Canonical.witness_formula,
    ``Surfaces.Red.Canonical.trace_divisor, ``Surfaces.Red.Canonical.trace_of_adjunction,
    ``Surfaces.Red.TraceDuality.curve_degree, ``Surfaces.Red.Canonical.curve_change,
    ``Surfaces.Red.Canonical.correction_degree]
  -- Check the ruling constructor separately for a trace required on its section.
  let ruling := (← getConstInfo ``Surfaces.Red.GeometricRuling.mk).type.getUsedConstants
  if ruling.contains ``Surfaces.Red.TraceDuality then
    throwError "GeometricRuling must not require a trace"
  let traceProof := #[``Surfaces.Red.CurveDuality.surjective_one,
    ``Surfaces.Red.CurveDuality.perfect_line, ``Surfaces.Red.CurveDuality.exists_line_trace,
    ``Surfaces.Red.TopTrace.perfect_sum, ``Surfaces.Red.TopTrace.perfect_cover,
    ``Surfaces.Red.TopTrace.pairing_injective, ``Surfaces.Red.CurveDuality.of_lines]
  let modelExclusions := intrinsic ++ larger ++
      #[``Surfaces.Red.SeparableHypotheses, ``Surfaces.Red.BirationalAlternative,
        ``Surfaces.Red.SectionRuling, ``Surfaces.Red.CurveFormula, ``Surfaces.Red.TraceRuling,
        ``Surfaces.Red.TraceModel, ``Surfaces.Red.CurveTraceHypotheses,
        ``Surfaces.Red.Canonical.Conclusion, ``Surfaces.Red.Canonical.FiniteDuality,
        ``Surfaces.Red.curveCanonicalDegree]
  let verticalProof := #[``Surfaces.Red.RegularSurface.supported_of_trivial,
    ``Surfaces.Red.RegularSurface.contracted_of_closed]
  let twistProof := #[``Surfaces.Red.ProjectiveLineFibers.prime_fiber,
    ``Surfaces.Red.ProjectiveLineFibers.fiber_class,
    ``Surfaces.Red.ProjectiveLineFibers.closed_of_orthogonal,
    ``Surfaces.Red.ProjectiveLineFibers.vertical_class, ``Surfaces.Red.ProjectiveLineFibers.descend,
    ``Surfaces.Red.RegularSurface.effective_fiber, ``Surfaces.Red.RegularSurface.effective_twist,
    ``Surfaces.Red.RegularSurface.riemannRoch, ``Surfaces.Red.RegularSurface.SerreTheory.adjunction]
  let noTwist := modelExclusions ++ #[``Surfaces.Red.RulingHypotheses, ``Surfaces.Red.RulingModel,
    ``Surfaces.Red.PullbackRuling, ``Surfaces.Red.GeometricHypotheses, ``Surfaces.Red.GeometricModel,
    ``Surfaces.Red.GeometricRuling]
  for ctor in #[``Surfaces.Red.SplittingRuling.mk, ``Surfaces.Red.SplittingRulingOver.mk,
      ``Surfaces.Red.SmoothSplittingRuling.mk] do
    let cover := (← getConstInfo ctor).type.getUsedConstants
    for name in #[``Surfaces.Red.RegularSurface.pairing, ``Surfaces.Red.Model.square,
        ``Surfaces.Red.curveCanonicalDegree, ``AlgebraicGeometry.Scheme.Hom.finrank,
        ``Module.finrank] do
      if cover.contains name then throwError "Numerical input {name} in {ctor}"
  let data := (← getConstInfo ``Surfaces.Red.SplittingRulingOver.mk).type.getUsedConstants
  if data.contains ``Algebra then
    throwError "The finite extension must be derived from the covering surface"
  let smooth := (← getConstInfo ``Surfaces.Red.SmoothSplittingRuling.mk).type.getUsedConstants
  for name in #[``Algebra, ``Surfaces.Red.TraceDuality,
      ``TauCeti.AlgebraicGeometry.LineBundleClass.pullback, ``Surfaces.Red.SplittingRulingOver] do
    if smooth.contains name then throwError "Unexpected smooth splitting input {name}"
  let relativeProof := #[``Surfaces.Red.SmoothSplittingRuling.relative,
    ``Surfaces.Red.SmoothSplittingRuling.cover,
    ``Surfaces.Red.SmoothSplittingRuling.constant_extension,
    ``Surfaces.Red.RegularSurface.trace_of_ranks, ``Surfaces.Red.RegularSurface.vanish_three,
    ``Surfaces.Red.RegularSurface.vanish_restriction, ``Surfaces.Red.TopTrace.of_lines,
    ``Surfaces.Red.TraceDuality.restrict, ``Surfaces.Red.FiniteProjection.push_dual,
    ``Surfaces.Red.FiniteProjection.project_natural, ``Surfaces.Red.FiniteProjection.compare_lines,
    ``Surfaces.Red.FiniteProjection.canonical_of_push,
    ``Surfaces.Red.RegularSurface.effective_zero_of_ample]
  let descent := #[``Surfaces.Red.SplittingRulingOver.cover,
    ``Surfaces.Red.SplittingRulingOver.constant_extension,
    ``Surfaces.Red.RegularSurface.factor_base,
    ``Surfaces.Red.SplittingRulingOver.relative_pairings,
    ``Surfaces.Red.ProjectiveLineRuling.relative,
    ``Surfaces.Red.ProjectiveLineFibers.canonical_twist,
    ``Surfaces.Red.RegularSurface.pairing_pullback_tower,
    ``Surfaces.Red.RegularSurface.pairing_cartier, ``Surfaces.Red.RegularSurface.numerical_pullback]
  let fixed := #[``Surfaces.Red.SplittingHypotheses, ``Surfaces.Red.SplittingModel,
    ``Surfaces.Red.SplittingRuling, ``Surfaces.Red.RegularSurface.pairing_pullback_finite_flat]
  let coverProof := #[``Surfaces.Red.Conic.Generic.split, ``Surfaces.Red.Conic.cover,
    ``Surfaces.Red.Conic.normalization_generic, ``Surfaces.Red.Conic.extend,
    ``Surfaces.Red.Conic.splitting_cover]
  let splitInputs := #[``Surfaces.Red.SmoothSplittingModel, ``Surfaces.Red.SmoothSplittingRuling,
    ``Surfaces.Red.SplittingModelWithExtension, ``Surfaces.Red.SplittingRulingOver,
    ``Surfaces.Red.ProjectiveLineModel, ``Surfaces.Red.ProjectiveLineRuling]
  let checks := [
    (``Surfaces.Red.Conic.Generic, splitInputs ++
      #[``Surfaces.Red.Conic.Split, ``Surfaces.Red.Conic.Presentation, ``Surfaces.Red.Model,
        ``Surfaces.Red.IsProjectiveLineBundle], #[]),
    (``Surfaces.Red.Conic.splitting_cover, splitInputs ++
      #[``Surfaces.Red.Conic.Presentation, ``Surfaces.Red.Conic.Presentations,
        ``Surfaces.Red.Model, ``Surfaces.Red.RegularSurface, ``Surfaces.Red.IsProjectiveLineBundle],
      coverProof ++ #[``Surfaces.Red.Conic.Generic, ``Surfaces.Red.Conic.Split]),
    (``Surfaces.Red.ConicHypotheses, noTwist ++ fixed ++ splitInputs ++
      #[``Surfaces.Red.SmoothSplittingHypotheses, ``Surfaces.Red.Conic.splitting_cover],
      #[``Surfaces.Red.NumericalFiniteness, ``Surfaces.Red.CanonicalExistence,
        ``Surfaces.Red.ClosedFiberGeometry, ``Surfaces.Red.ConicModel,
        ``Surfaces.Red.ConicRuling, ``Surfaces.Red.Conic.Generic,
        ``Surfaces.Red.Conic.Presentations, ``Surfaces.Red.Conic.Presentation]),
    (``Surfaces.Red.regularCase_of_generic_conic, larger ++ fixed,
      coverProof ++ relativeProof ++ descent ++ curveProof ++ traceProof ++ verticalProof ++
      #[``Surfaces.Red.ConicModel.smoothSplitting, ``Surfaces.Red.ConicRuling.splitting,
        ``Surfaces.Red.Conic.section_image, ``Surfaces.Red.IsProjectiveLineBundle.reindex,
        ``Surfaces.Red.RegularSurface.curve_prime, ``Surfaces.Red.SplittingRulingOver.square,
        ``Surfaces.Red.ClosedFiberGeometry.reduced_over_base]),
    (``Surfaces.Red.SmoothSplittingHypotheses, noTwist ++ fixed ++
      #[``Surfaces.Red.ProjectiveLineHypotheses, ``Surfaces.Red.ProjectiveLineModel,
        ``Surfaces.Red.SplittingHypothesesWithExtension, ``Surfaces.Red.SplittingRulingOver,
        ``Surfaces.Red.SplittingModelWithExtension],
      #[``Surfaces.Red.NumericalFiniteness, ``Surfaces.Red.CanonicalExistence,
        ``Surfaces.Red.ClosedFiberGeometry, ``Surfaces.Red.SmoothSplittingModel,
        ``Surfaces.Red.SmoothSplittingRuling, ``Surfaces.Red.ProjectiveLineRuling]),
    (``Surfaces.Red.SmoothSplittingRuling.relative, fixed ++
      #[``Surfaces.Red.SplittingRulingOver, ``Surfaces.Red.SmoothSplittingModel,
        ``Surfaces.Red.CurveFormula], relativeProof),
    (``Surfaces.Red.regularCase_of_smooth_splitting_cover, larger ++ fixed,
      relativeProof ++ descent ++ curveProof ++ traceProof ++ verticalProof ++
      #[``Surfaces.Red.SmoothSplittingModel.withExtension,
        ``Surfaces.Red.SmoothSplittingRuling.toOver, ``Surfaces.Red.SplittingRulingOver.square,
        ``Surfaces.Red.ClosedFiberGeometry.reduced_over_base]),
    (``Surfaces.Red.SplittingHypothesesWithExtension, noTwist ++ fixed ++
      #[``Surfaces.Red.ProjectiveLineHypotheses, ``Surfaces.Red.ProjectiveLineModel],
      #[``Surfaces.Red.NumericalFiniteness, ``Surfaces.Red.CanonicalExistence,
        ``Surfaces.Red.ClosedFiberGeometry, ``Surfaces.Red.SplittingModelWithExtension,
        ``Surfaces.Red.SplittingRulingOver, ``Surfaces.Red.ProjectiveLineRuling]),
    (``Surfaces.Red.SplittingRulingOver.square, fixed ++
      #[``Surfaces.Red.SectionRuling, ``Surfaces.Red.CurveFormula,
        ``Surfaces.Red.SplittingModelWithExtension],
      descent ++ twistProof ++ #[``Surfaces.Red.SplittingRulingOver.constants,
        ``Surfaces.Red.SplittingRulingOver.section_comp, ``Surfaces.Red.CurveDuality.exists_trace]),
    (``Surfaces.Red.regularCase_of_splitting_cover_with_extension, larger ++ fixed,
      descent ++ curveProof ++ traceProof ++ verticalProof ++
      #[``Surfaces.Red.SplittingRulingOver.square,
        ``Surfaces.Red.SplittingModelWithExtension.reduced,
        ``Surfaces.Red.ClosedFiberGeometry.reduced_over_base]),
    (``Surfaces.Red.SplittingHypotheses, noTwist ++
      #[``Surfaces.Red.ProjectiveLineHypotheses, ``Surfaces.Red.ProjectiveLineModel],
      #[``Surfaces.Red.NumericalFiniteness, ``Surfaces.Red.CanonicalExistence,
        ``Surfaces.Red.ClosedFiberGeometry, ``Surfaces.Red.SplittingModel,
        ``Surfaces.Red.SplittingRuling, ``Surfaces.Red.ProjectiveLineRuling]),
    (``Surfaces.Red.SplittingRuling.square,
      #[``Surfaces.Red.SectionRuling, ``Surfaces.Red.CurveFormula, ``Surfaces.Red.SplittingModel],
      descent ++ twistProof ++ #[``Surfaces.Red.SplittingRuling.toOver,
        ``Surfaces.Red.CurveDuality.exists_trace]),
    (``Surfaces.Red.regularCase_of_splitting_cover, larger,
      descent ++ curveProof ++ traceProof ++ verticalProof ++
      #[``Surfaces.Red.SplittingModel.withExtension, ``Surfaces.Red.SplittingModel.reduced,
        ``Surfaces.Red.ClosedFiberGeometry.reduced_over_base]),

    (``Surfaces.Red.ProjectiveLineHypotheses, noTwist,
      #[``Surfaces.Red.NumericalFiniteness, ``Surfaces.Red.CanonicalExistence,
        ``Surfaces.Red.ClosedFiberGeometry, ``Surfaces.Red.ProjectiveLineModel,
        ``Surfaces.Red.ProjectiveLineRuling, ``Surfaces.Red.IsProjectiveLineBundle]),
    (``Surfaces.Red.ProjectiveLineRuling, noTwist ++
      #[``Surfaces.Red.Contracted, ``Surfaces.Red.ProjectiveLineFibers,
        ``TauCeti.AlgebraicGeometry.LineBundleClass.pullback, ``AlgebraicGeometry.Smooth],
      #[``Surfaces.Red.Model, ``Surfaces.Red.IsProjectiveLineBundle]),
    (``Surfaces.Red.ProjectiveLineFibers.canonical_twist, noTwist ++
      #[``Surfaces.Red.Model, ``Surfaces.Red.ProjectiveLineRuling, ``Surfaces.Red.vertical_pairing,
        ``Surfaces.Red.RegularSurface.vertical_pullback], twistProof),
    (``Surfaces.Red.regularCase_of_projective_line_bundle, larger,
      branches ++ curveProof ++ traceProof ++ verticalProof ++ twistProof ++
      #[``Surfaces.Red.ProjectiveLineModel.ruling, ``Surfaces.Red.ProjectiveLineRuling.pullback,
        ``Surfaces.Red.IsProjectiveLineBundle.smooth, ``Surfaces.Red.IsProjectiveLineBundle.fibers,
        ``Surfaces.Red.ProjectiveLineFibers.canonical_twist, ``Surfaces.Red.SectionRuling.square]),

    (``Surfaces.Red.RulingHypotheses, modelExclusions ++
      #[``Surfaces.Red.GeometricHypotheses, ``Surfaces.Red.GeometricModel,
        ``Surfaces.Red.GeometricRuling],
      #[``Surfaces.Red.NumericalFiniteness, ``Surfaces.Red.CanonicalExistence,
        ``Surfaces.Red.ClosedFiberGeometry, ``Surfaces.Red.RulingModel,
        ``Surfaces.Red.PullbackRuling]),
    (``Surfaces.Red.PullbackRuling, modelExclusions ++
      #[``Surfaces.Red.Contracted, ``Surfaces.Red.GeometricRuling], #[``Surfaces.Red.Model]),
    (``Surfaces.Red.RegularSurface.vertical_pullback, modelExclusions ++
      #[``Surfaces.Red.Model, ``Surfaces.Red.PullbackRuling, ``Surfaces.Red.GeometricRuling,
        ``Surfaces.Red.vertical_pairing], verticalProof),
    (``Surfaces.Red.regularCase_of_pullback_ruling, larger,
      branches ++ curveProof ++ traceProof ++ verticalProof ++
      #[``Surfaces.Red.RulingModel.geometric, ``Surfaces.Red.PullbackRuling.geometric,
        ``Surfaces.Red.RegularSurface.vertical_pullback, ``Surfaces.Red.vertical_pairing,
        ``Surfaces.Red.SectionRuling.square, ``Surfaces.Red.CurveDuality.exists_trace]),
    (``Surfaces.Red.GeometricHypotheses, modelExclusions,
      #[``Surfaces.Red.NumericalFiniteness, ``Surfaces.Red.CanonicalExistence,
        ``Surfaces.Red.ClosedFiberGeometry, ``Surfaces.Red.GeometricModel,
        ``Surfaces.Red.GeometricRuling]),
    (``Surfaces.Red.CurveDuality.exists_trace, intrinsic ++ larger ++
      #[``Surfaces.Red.RegularSurface, ``Surfaces.Red.Model, ``Surfaces.Red.GeometricRuling,
        ``Surfaces.Red.TraceRuling, ``Surfaces.Red.SectionRuling, ``Surfaces.Red.CurveFormula,
        ``Surfaces.Red.IsCanonical, ``Surfaces.Red.CanonicalExistence], traceProof),
    (``Surfaces.Red.regularCase_of_geometric_model, larger, branches ++ curveProof ++ traceProof ++
      #[``Surfaces.Red.GeometricModel.toTraceModel, ``Surfaces.Red.GeometricRuling.toTraceRuling,
        ``Surfaces.Red.Model.section_regular, ``Surfaces.Red.Model.section_constants,
        ``Surfaces.Red.LinearSystem.ample_inverse, ``Surfaces.Red.CurveDuality.exists_trace,
        ``Surfaces.Red.CurveFormula.of_trace, ``Surfaces.Red.CurveFormula.reduced]),
    (``Surfaces.Red.CurveTraceHypotheses, intrinsic ++ larger ++
      #[``Surfaces.Red.SeparableHypotheses, ``Surfaces.Red.BirationalAlternative,
        ``Surfaces.Red.SectionRuling, ``Surfaces.Red.CurveFormula,
        ``Surfaces.Red.Canonical.Conclusion, ``Surfaces.Red.Canonical.FiniteDuality,
        ``Surfaces.Red.curveCanonicalDegree],
      #[``Surfaces.Red.NumericalFiniteness, ``Surfaces.Red.CanonicalExistence,
        ``Surfaces.Red.ClosedFiberGeometry, ``Surfaces.Red.TraceModel,
        ``Surfaces.Red.TraceRuling, ``Surfaces.Red.TraceDuality]),
    (``Surfaces.Red.CurveFormula.of_trace, larger ++
      #[``Surfaces.Red.RegularCase, ``Surfaces.Red.RegularSurface, ``Surfaces.Red.TraceRuling,
        ``Surfaces.Red.SectionRuling, ``Surfaces.Red.CurveFormula.reduced,
        ``Surfaces.Red.CurveFormula.of_canonical], curveProof),
    (``Surfaces.Red.regularCase_of_curve_duality, larger, branches ++ curveProof ++
      #[``Surfaces.Red.TraceModel.alternative, ``Surfaces.Red.TraceRuling.toSectionRuling,
        ``Surfaces.Red.TraceRuling.constants, ``Surfaces.Red.CurveFormula.of_trace,
        ``Surfaces.Red.CurveFormula.reduced]),
    (``Surfaces.Red.SeparableHypotheses, intrinsic ++ larger ++
      #[``Surfaces.Red.FiberGeometry, ``Surfaces.Red.RulingFiber],
      #[``Surfaces.Red.NumericalFiniteness, ``Surfaces.Red.CanonicalExistence,
        ``Surfaces.Red.ClosedFiberGeometry, ``Surfaces.Red.BirationalAlternative,
        ``Surfaces.Red.SectionRuling, ``Surfaces.Red.CurveFormula]),
    (``Surfaces.Red.ClosedFiberGeometry.resolve_change,
      larger ++ #[``Surfaces.Red.Canonical.finite_obstruction, ``Surfaces.Red.BirationalAlternative,
        ``Surfaces.Red.CanonicalExistence, ``AlgebraicGeometry.GeometricallyReduced],
      #[``Surfaces.Red.RegularSurface.finite_witness_resolution,
        ``Surfaces.Red.IntersectionGeometry.resolve_change, ``Surfaces.Red.residueDegree_odd]),
    (``Surfaces.Red.ClosedFiberGeometry.reduced_over_base,
      larger ++ #[``Surfaces.Red.BirationalAlternative, ``Surfaces.Red.SectionRuling],
      #[``Surfaces.Red.RegularSurface.reduced_of_resolved_changes,
        ``Surfaces.Red.ClosedFiberGeometry.resolve_change,
        ``Surfaces.Red.Canonical.finite_obstruction,
        ``Surfaces.Red.RegularSurface.canonical_zero_extension,
        ``Surfaces.Red.reduced_of_extension]),
    (``Surfaces.Red.BirationalAlternative.reduced,
      larger ++ #[``Surfaces.Red.NumericalFiniteness, ``Surfaces.Red.CanonicalExistence,
        ``Surfaces.Red.ClosedFiberGeometry, ``Surfaces.Red.Model.terminate],
      #[``Surfaces.Red.SectionRuling.reduced, ``Surfaces.Red.reduced_birational,
        ``Surfaces.Red.frobenius_test]),
    (``Surfaces.Red.regularCase_of_separable_hypotheses, larger, branches ++ criteria ++
      #[``Surfaces.Red.residueDegree_odd, ``Surfaces.Red.RulingIntersections.exclude]),
    (``Surfaces.Red.CanonicalExistence,
      intrinsic ++ #[``Surfaces.Red.TestDegrees, ``Surfaces.Red.ClosedFiberGeometry],
      #[``Surfaces.Red.IsCanonical, ``Surfaces.Red.RegularSurface]),
    (``Surfaces.Red.RegularSurface.canonical_zero_extension,
      intrinsic ++ #[``Surfaces.Red.CanonicalExistence],
      #[``Surfaces.Red.RegularSurface.canonical_class_extension, ``Surfaces.Red.Curve.zero_over]),
    (``Surfaces.Red.regularCase_of_separable_closure, #[],
      #[``Surfaces.Red.RegularSurface.separable_extension, ``Surfaces.Red.regular_tensor,
        ``Surfaces.Red.RegularSurface.scalar_constants, ``Surfaces.Red.reduced_of_extension,
        ``Surfaces.Red.RegularSurface.finite_of_extension_squares,
        ``Surfaces.Red.RegularSurface.canonical_zero_extension,
        ``Surfaces.Red.SeparableHypotheses.of_classification,
        ``Surfaces.Red.ClassificationHypothesis.alternative,
        ``Surfaces.Red.regularCase_of_separable_hypotheses, ``Surfaces.Red.residueDegree_odd]),

    (``Surfaces.Red.ClosedFiberGeometry,
      intrinsic ++ #[``Surfaces.Red.FiberGeometry, ``Surfaces.Red.HorizontalFibers,
        ``Surfaces.Red.RulingFiber, ``Surfaces.Red.residueDegree_odd],
      #[``Surfaces.Red.ClosedRulingFiber, ``Surfaces.Red.Model.CurveRuling.degree]),
    (``Surfaces.Red.regularCase_of_closed_fiber_geometry, #[],
      criteria ++ #[``Surfaces.Red.ClosedRulingFiber.toRulingFiber,
        ``Surfaces.Red.Model.CurveRuling.contracted_of_closed_image,
        ``Surfaces.Red.residueDegree_eq_pow, ``Surfaces.Red.residueDegree_odd,
        ``Surfaces.Red.RulingIntersections.exclude]),
    (``Surfaces.Red.FiberGeometry, intrinsic,
      #[``Surfaces.Red.RulingFiber, ``Surfaces.Red.Model.CurveRuling.degree]),
    (``Surfaces.Red.Model.CurveRuling.isIso_iff_degree_one, intrinsic,
      #[``Surfaces.Red.Model.CurveRuling.finite_flat, ``Surfaces.Red.Model.CurveRuling.rank]),
    (``Surfaces.Red.regularCase_of_fiber_geometry, #[],
      criteria ++ #[``Surfaces.Red.RulingFiber.intersections,
        ``Surfaces.Red.FiberDegrees.horizontal,
        ``Surfaces.Red.RulingIntersections.exclude]),
    (``Surfaces.Red.ResolutionGeometry, excluded, #[``Surfaces.Red.RuledSection]),
    (``Surfaces.Red.IntersectionGeometry, beforeSection, #[``Surfaces.Red.RulingIntersections]),
    (``Surfaces.Red.FiberDegrees, beforeSection, #[``Surfaces.Red.ExceptionalData]),
    (``Surfaces.Red.RulingIntersections.exclude, globalData,
      #[``Surfaces.Red.FiberDegrees.sectionBound, ``Surfaces.Red.FiberDegrees.horizontal,
        ``Surfaces.Red.FiberDegrees.positiveMultiplicity, ``Surfaces.Red.FiberDegrees.vertical,
        ``Surfaces.Red.NumericalResolution.exclude]),
    (``Surfaces.Red.regularCase_of_intersection_geometry, #[],
      #[``Surfaces.Red.RulingIntersections.exclude])]
  for (root, forbidden, required) in checks do
    let mut seen : NameSet := {}
    let mut pending := [root]
    while let name :: rest := pending do
      pending := rest
      if seen.contains name then continue
      if forbidden.contains name then
        throwError "Unexpected dependency of {root} on {name}"
      let some idx := env.getModuleIdxFor? name | continue
      unless (`Surfaces.Red).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
      let some decl := env.find? name | throwError "Missing declaration {name}"
      seen := seen.insert name
      -- The one occurrence of geometric reducedness allowed in the inputs
      -- is the base curve in CurveFormula, audited by curve_formula_iff_integral.
      for dep in decl.getUsedConstantsAsSet.toList do
        if root == ``Surfaces.Red.SeparableHypotheses && name == ``Surfaces.Red.CurveFormula &&
            dep == ``AlgebraicGeometry.GeometricallyReduced then continue
        pending := dep :: pending
    for target in required do
      unless seen.contains target do throwError "The traversal of {root} missed {target}"
    logInfo m!"Checked {seen.size} Red declarations reachable from {root}."
