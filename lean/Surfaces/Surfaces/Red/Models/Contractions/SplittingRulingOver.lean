/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.CartierPairing
public import Surfaces.Red.Models.Contractions.ProjectiveLineRuling

/-! # Relative canonical descent over the constant field of the splitting cover -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {k : Type u} [Field k] {A : Model k} {p : ℕ}

/-- The split calculation in Lemma `lemma-KXC-square`. The relative canonical
divisor has square zero and pairs with every base class by minus twice its degree. -/
theorem ProjectiveLineRuling.relative (R : ProjectiveLineRuling A)
    {W : InvertibleSheaf (prime R.S).subscheme} {G : SchemeWeilDivisor A.X}
    (rep : A.regular.line G = LineBundleClass.pullback R.g (LineBundleClass.mk W)) :
    let _ := curveOver k R.S
    TraceDuality k (prime R.S).subscheme 1 W.obj →
    A.regular.pairing (A.K - G) (A.K - G) = 0 ∧
      ∀ (L : LineBundleClass (prime R.S).subscheme) (D : SchemeWeilDivisor A.X),
        A.regular.line D = LineBundleClass.pullback R.g L →
        A.regular.pairing (A.K - G) D = -2 * LineBundleClass.eulerDegree k L := by
  intro over can
  have := A.regular.prime_curve R.S
  have := A.regular.proper
  have bundle : IsProjectiveLineBundle k R.g := R.bundle
  have := A.section_regular R.S R.g R.section_eq bundle.smooth
  have : IsProper (R.g ≫ (prime R.S).subschemeι ≫ (A.X ↘ Spec (.of k))) := by
    rw [R.over]
    exact A.regular.proper
  have := IsProper.of_comp R.g ((prime R.S).subschemeι ≫ (A.X ↘ Spec (.of k)))
  obtain ⟨M, twist⟩ := bundle.fibers.canonical_twist A.regular R.over A.serre R.S
    (by rw [R.section_eq]; infer_instance)
  have orth {D E : SchemeWeilDivisor A.X} {U V : LineBundleClass (prime R.S).subscheme}
      (d : A.regular.line D = LineBundleClass.pullback R.g U)
      (e : A.regular.line E = LineBundleClass.pullback R.g V) :
      A.regular.pairing D E = 0 := by
    obtain ⟨T, vt, rt⟩ := A.regular.vertical_pullback (A.regular.curveDim R.S).le R.g U
    rw [A.regular.pairing_congr (d.trans rt.symm)]
    exact vertical_pairing R.g T vt e
  have mixed (L : LineBundleClass (prime R.S).subscheme) (D : SchemeWeilDivisor A.X)
      (d : A.regular.line D = LineBundleClass.pullback R.g L) :
      A.regular.pairing A.K D = -2 * LineBundleClass.eulerDegree k L := by
    have z := orth twist d
    rw [two_smul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      A.regular.pairing_eq_degree, d, intersectionNumber_def, pullback_comp, R.section_eq,
      pullback_id] at z
    omega
  refine ⟨?_, fun L D d ↦ ?_⟩
  · have z := orth twist twist
    have adj := A.serre.adjunction R.S
    unfold row at adj
    simp only [two_smul, map_add, LinearMap.add_apply, pairing_single, one_mul,
      A.regular.pairing_comm A.K (Finsupp.single R.S 1)] at z
    have m := mixed _ _ rep
    rw [eulerDegree_mk, can.curve_degree] at m
    change A.regular.pairing A.K G =
      -2 * (2 * (curveGenus k R.S : ℤ) - 2 * weight k R.S) at m
    simp only [map_sub, LinearMap.sub_apply, orth rep rep, A.regular.pairing_comm G A.K]
    linarith
  · rw [map_sub, LinearMap.sub_apply, orth rep d, sub_zero, mixed L D d]

/-- A smooth ruling split by a finite dominant cover of its normal projective base.
The covering model and its section use their own field of constants l. The
structure of a finite extension of k on l will follow from properness. -/
structure SmoothSplittingRuling (A : Model k) (l : Type u) [Field l] where
  C : Scheme.{u}
  [base : C.Over (Spec (.of k))]
  curve : C.IsCurveOver k
  normal : IsNormalScheme C
  ample : ∃ a : LineBundleClass C, a.IsAmple
  f : A.X ⟶ C
  smooth : Smooth f
  over : f ≫ C ↘ Spec (.of k) = A.X ↘ Spec (.of k)
  B : Model l
  R : ProjectiveLineRuling B
  h : (prime R.S).subscheme ⟶ C
  finite : IsFinite h
  dominant : IsDominant h
  φ : B.X ⟶ A.X
  cartesian : IsPullback φ R.g f h

attribute [instance] SmoothSplittingRuling.base

namespace SmoothSplittingRuling

variable {l : Type u} [Field l] (S : SmoothSplittingRuling A l)

/-- The section upstairs exhibits the curve cover as a composite through f. -/
theorem section_comp :
    ((prime S.R.S).subschemeι ≫ S.φ) ≫ S.f = S.h := by
  rw [Category.assoc, S.cartesian.w, ← Category.assoc, S.R.section_eq, Category.id_comp]

/-- The base change has the same positive rank as the curve cover. -/
theorem cover :
    Flat S.h ∧ IsFinite S.φ ∧ Flat S.φ ∧
    ∃ n : ℕ, 0 < n ∧ (∀ c, S.h.finrank c = n) ∧ ∀ x, S.φ.finrank x = n := by
  let _ := curveOver l S.R.S
  have := S.B.regular.prime_curve S.R.S
  have := S.curve
  have := S.normal
  have := S.finite
  have := S.dominant
  have := Scheme.IsCurveOver.isNoetherian k S.C
  have (y : CodimensionOnePoint S.C) :
      IsDiscreteValuationRing (S.C.presheaf.stalk (y : S.C)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ y.property
  have := Scheme.valuationRing_stalk_of_topologicalKrullDim_le_one
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := S.C) k).le
  have := S.h.flat_of_isDominant_of_valuationRing
  have : IsFinite S.φ := MorphismProperty.of_isPullback (P := @IsFinite) S.cartesian.flip S.finite
  have : Flat S.φ := MorphismProperty.of_isPullback (P := @Flat) S.cartesian.flip inferInstance
  have rank := S.h.finrank_eq_finrank_fieldRange_functionFieldMap
  refine ⟨inferInstance, inferInstance, inferInstance, _, ?_, rank, fun x ↦ ?_⟩
  · rw [← rank (S.h (genericPoint (prime S.R.S).subscheme))]
    exact S.h.one_le_finrank_map _
  · exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ S.cartesian.flip x).trans (rank _)

/-- The structure map induced by the surface projection also gives the
structure map induced by the curve cover. -/
theorem constant_extension :
    ∃ (_ : Algebra k l), FiniteDimensional k l ∧
      (S.B.X ↘ Spec (.of l)) ≫ Spec.algebraMap k l = S.φ ≫ A.X ↘ Spec (.of k) ∧
      ((prime S.R.S).subschemeι ≫ S.B.X ↘ Spec (.of l)) ≫ Spec.algebraMap k l =
        S.h ≫ S.C ↘ Spec (.of k) := by
  have := A.regular.proper
  have := S.cover.2.1
  obtain ⟨alg, fin, base⟩ := S.B.regular.factor_base (S.φ ≫ A.X ↘ Spec (.of k))
  refine ⟨alg, fin, base, ?_⟩
  erw [Category.assoc, base, ← S.over, ← Category.assoc S.φ,
    ← Category.assoc, ← Category.assoc, S.section_comp]

end SmoothSplittingRuling

/-- Compatibility interface for callers supplying relative canonical base change. -/
structure SplittingRulingOver (A : Model k) (l : Type u) [Field l] where
  C : Scheme.{u}
  [base : C.Over (Spec (.of k))]
  curve : C.IsCurveOver k
  normal : IsNormalScheme C
  ample : ∃ a : LineBundleClass C, a.IsAmple
  f : A.X ⟶ C
  smooth : Smooth f
  over : f ≫ C ↘ Spec (.of k) = A.X ↘ Spec (.of k)
  B : Model l
  R : ProjectiveLineRuling B
  h : (prime R.S).subscheme ⟶ C
  finite : IsFinite h
  dominant : IsDominant h
  φ : B.X ⟶ A.X
  cartesian : IsPullback φ R.g f h
  relative : let _ := curveOver l R.S
             ∀ (W : InvertibleSheaf C) (W' : InvertibleSheaf (prime R.S).subscheme),
               TraceDuality k C 1 W.obj → TraceDuality l (prime R.S).subscheme 1 W'.obj →
               pullback φ (A.regular.line A.K / pullback f (LineBundleClass.mk W)) =
                 B.regular.line B.K / pullback R.g (LineBundleClass.mk W')

attribute [instance] SplittingRulingOver.base

namespace SplittingRulingOver

variable {l : Type u} [Field l] (S : SplittingRulingOver A l)

/-- Forget the compatibility of the relative canonical classes. -/
def geometry : SmoothSplittingRuling A l :=
  ⟨S.C, S.curve, S.normal, S.ample, S.f, S.smooth, S.over, S.B, S.R, S.h,
    S.finite, S.dominant, S.φ, S.cartesian⟩

/-- The section upstairs exhibits the curve cover as a composite through f. -/
theorem section_comp :
    ((prime S.R.S).subschemeι ≫ S.φ) ≫ S.f = S.h := by
  exact S.geometry.section_comp

/-- The original model gives exact constants on C, even when the cover gains constants. -/
theorem constants : Function.Bijective (baseRingToGlobalSections k S.C) := by
  have := S.curve
  have := A.regular.proper
  have : IsProper (S.f ≫ S.C ↘ Spec (.of k)) := by rw [S.over]; infer_instance
  have := IsProper.of_comp S.f (S.C ↘ Spec (.of k))
  have : IsDominant (((prime S.R.S).subschemeι ≫ S.φ) ≫ S.f) := by
    rw [S.section_comp]
    exact S.dominant
  have : IsDominant S.f := IsDominant.of_comp ((prime S.R.S).subschemeι ≫ S.φ) S.f
  have := IsSchemeTheoreticallyDominant.of_isDominant S.f
  refine ⟨(baseRingToGlobalSections k S.C).injective, fun b ↦ ?_⟩
  obtain ⟨a, ha⟩ := A.regular.constants.2 (S.f.appTop b)
  refine ⟨a, ?_⟩
  apply S.f.app_injective ⊤
  change S.f.appTop (baseRingToGlobalSections k S.C a) = S.f.appTop b
  rw [← ha, baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, S.over]
  rfl

/-- The base change has the same positive rank as the curve cover. -/
theorem cover :
    Flat S.h ∧ IsFinite S.φ ∧ Flat S.φ ∧
    ∃ n : ℕ, 0 < n ∧ (∀ c, S.h.finrank c = n) ∧ ∀ x, S.φ.finrank x = n :=
  S.geometry.cover

/-- The structure map induced by the surface projection also gives the
structure map induced by the curve cover. -/
theorem constant_extension :
    ∃ (_ : Algebra k l), FiniteDimensional k l ∧
      (S.B.X ↘ Spec (.of l)) ≫ Spec.algebraMap k l = S.φ ≫ A.X ↘ Spec (.of k) ∧
      ((prime S.R.S).subschemeι ≫ S.B.X ↘ Spec (.of l)) ≫ Spec.algebraMap k l =
        S.h ≫ S.C ↘ Spec (.of k) :=
  S.geometry.constant_extension

/-- Descent by cancellation of the common positive degree. Here F represents
the pullback of the dualizing line on C. No sign condition on K² is used. -/
theorem relative_pairings {W : InvertibleSheaf S.C} (can : TraceDuality k S.C 1 W.obj)
    {F : SchemeWeilDivisor A.X} (rep : A.regular.line F = pullback S.f (LineBundleClass.mk W)) :
    A.regular.pairing (A.K - F) (A.K - F) = 0 ∧
    A.regular.pairing (A.K - F) F = -2 * curveCanonicalDegree k S.C := by
  let _ := curveOver l S.R.S
  have := S.curve
  have := S.normal
  have := S.finite
  let _ : (prime S.R.S).subscheme.Over (Spec (.of k)) := ⟨S.h ≫ S.C ↘ Spec (.of k)⟩
  have : S.h.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsProper ((prime S.R.S).subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (S.h ≫ S.C ↘ Spec (.of k)))
  have := S.B.regular.prime_curve S.R.S
  have bundle : IsProjectiveLineBundle l S.R.g := S.R.bundle
  have := S.B.section_regular S.R.S S.R.g S.R.section_eq bundle.smooth
  obtain ⟨a, amp⟩ := S.B.regular.ample
  obtain ⟨W', can'⟩ := CurveDuality.exists_trace
    (S.B.section_constants S.R.S S.R.g S.R.section_eq)
    (LinearSystem.ample_inverse (prime S.R.S).subschemeι amp)
  obtain ⟨G, rg⟩ := S.B.regular.line_surjective (pullback S.R.g (LineBundleClass.mk W'))
  obtain ⟨zero, mixed⟩ := S.R.relative rg can'
  have rel : S.B.regular.line (S.B.K - G) = pullback S.φ (A.regular.line (A.K - F)) := by
    rw [S.B.regular.line_sub, rg, A.regular.line_sub, rep, S.relative W W' can can']
  obtain ⟨flat, fin, flat', n, pos, rank, rank'⟩ := S.cover
  obtain ⟨alg, finite, base, sectionBase⟩ := S.constant_extension
  have comp : ((prime S.R.S).subscheme ↘ Spec (.of l)) ≫ Spec.algebraMap k l =
      (prime S.R.S).subscheme ↘ Spec (.of k) := sectionBase
  have nz : (n : ℤ) ≠ 0 := by omega
  have dim := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := S.C) k).le
  have : RelativeDimensionLE 1 (S.C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr dim
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k dim
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    (S.B.regular.curveDim S.R.S).le
  constructor
  · apply mul_left_cancel₀ nz
    rw [← A.regular.pairing_pullback_tower S.B.regular S.φ base rank' rel rel, zero,
      mul_zero, mul_zero]
  · obtain ⟨D, rd⟩ := S.B.regular.line_surjective (pullback S.φ (A.regular.line F))
    have d := rd
    rw [rep, pullback_comp, S.cartesian.w, ← pullback_comp] at d
    apply mul_left_cancel₀ nz
    rw [← A.regular.pairing_pullback_tower S.B.regular S.φ base rank' rd rel,
      mixed _ _ d, mul_left_comm, ← eulerDegree_eq_finrank_mul comp,
      eulerDegree_pullback_of_finrank_eq k S.h rank, eulerDegree_mk, can.curve_degree]
    ring

/-- The canonical square on the original, possibly nonsplit ruling. -/
theorem square : A.square = -4 * curveCanonicalDegree k S.C := by
  have := S.curve
  have := S.normal
  have := A.regular.proper
  have : IsProper (S.f ≫ S.C ↘ Spec (.of k)) := by rw [S.over]; infer_instance
  have := IsProper.of_comp S.f (S.C ↘ Spec (.of k))
  obtain ⟨a, amp⟩ := S.ample
  obtain ⟨W, can⟩ := CurveDuality.exists_trace S.constants amp
  obtain ⟨F, vertical, rep⟩ := A.regular.vertical_pullback
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le S.f (LineBundleClass.mk W)
  obtain ⟨zero, mixed⟩ := S.relative_pairings can rep
  have ff := vertical_pairing S.f F vertical rep
  simp only [map_sub, LinearMap.sub_apply, ff, A.regular.pairing_comm F A.K] at zero mixed
  unfold Model.square
  linarith

include S in
theorem reduced [ExpChar k p] (hp : 5 ≤ p) (nonneg : 0 ≤ A.square) :
    GeometricallyReduced (A.X ↘ Spec (.of k)) := by
  have := S.curve
  have := S.normal
  obtain ⟨a, amp⟩ := S.ample
  obtain ⟨W, can⟩ := CurveDuality.exists_trace S.constants amp
  rw [S.square] at nonneg
  have := (CurveFormula.of_trace (by omega : 3 ≤ p) S.constants can).reduced hp (by omega)
  have := S.smooth
  rw [← S.over]
  exact reduced_smooth _ _

end SplittingRulingOver

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The splitting model may have a larger constant field than the original model. -/
@[expose] def SplittingModelWithExtension (h : RegularSurface k X) (p : ℕ) [ExpChar k p] : Prop :=
  let _ := h.integral
  ∃ B : Model k, Nonempty (X.functionField ≃ₐ[k] B.X.functionField) ∧
    (IsNormalScheme (Limits.pullback (B.X ↘ Spec (.of k)) (frobeniusBase k p)) ∨
      (0 ≤ B.square ∧ ∃ (l : Type u) (_ : Field l), Nonempty (SplittingRulingOver B l)))

/-- Use the canonical square downstairs and transfer reducedness by birationality. -/
theorem SplittingModelWithExtension.reduced [ExpChar k p] {h : RegularSurface k X}
    (model : SplittingModelWithExtension h p)
    (hp : 7 ≤ p) : GeometricallyReduced (X ↘ Spec (.of k)) := by
  have := h.integral
  obtain ⟨B, ⟨e⟩, normal | ⟨nn, l, field, ⟨ruling⟩⟩⟩ := model
  · apply (reduced_birational e).mpr
    rw [frobenius_test (show 1 < p by omega)]
    infer_instance
  · exact (reduced_birational e).mpr (ruling.reduced (show 5 ≤ p by omega) nn)

end Surfaces.Red
