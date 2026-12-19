/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Normalized
public import Surfaces.Red.Frobenius.Descent
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality
public import Surfaces.Red.Intersection.Contraction
public import Surfaces.Red.Duality.Symmetry
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-! # The nontrivial canonical class in §5, with zero boundary -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {X Z C : Scheme.{u}} {p : ℕ}

/-- Smooth morphisms preserve geometric reducedness of the base over a field. -/
theorem reduced_smooth (g : Z ⟶ C) [Smooth g] (f : C ⟶ Spec (.of k))
    [GeometricallyReduced f] : GeometricallyReduced (g ≫ f) := by
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  let u := Spec.algebraMap k L
  have : IsReduced (pullback f u) := inferInstance
  have := (pullback.snd g (pullback.fst f u)).isReduced_of_smooth
  exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso f u g).inv

/-- Degree form of the canonical divisor formula on a non-reduced base change
of a curve. Allow scaling by the change of ground field on the normalization. -/
def CurveFormula (p : ℕ) (f : C ⟶ Spec (.of k)) (d : ℤ) : Prop :=
  ¬ GeometricallyReduced f → ∃ scale d' t : ℤ,
    0 < scale ∧ -2 ≤ d' ∧ 0 < t ∧ scale * d = d' + (p - 1 : ℤ) * t

open TauCeti SchemeWeilDivisor in
/-- Take degrees in the canonical relation on the normalized curve. The scale
records pullback of the downstairs degree. -/
theorem CurveFormula.of_canonical (hp : 1 < p) {f : C ⟶ Spec (.of k)} {d : ℤ}
    {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [Y.IsCurveOver K]
    [IsNormalScheme Y] [IsNoetherian Y] {pull KY : SchemeWeilDivisor Y}
    (can : Canonical.Conclusion p pull KY (¬ GeometricallyReduced f))
    {scale : ℤ} (pos : 0 < scale)
    (deg : relativeDegree (Y ↘ Spec (.of K)) pull = scale * d)
    (closed : IsIntegrallyClosedIn K Y.functionField)
    (rep : let _ := Scheme.IsSeparated.of_isSeparated (Y ↘ Spec (.of K))
           let _ : ∀ t : CodimensionOnePoint Y,
              IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
            fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
           let hF := Scheme.IsCurveOver.isFunctionField (X := Y) (k := K)
           (Place.orderSystem hF).divisorClass
             (equivFunctionFieldDivisor (Scheme.IsCurveOver.valuativeCriterion_existence K Y)
               (Scheme.IsCurveOver.coheight_le_one (X := Y) (k := K)) KY) =
             canonicalClass hF closed) :
    CurveFormula p f d := by
  intro bad
  obtain ⟨M, F, mov, fixed, eq, ne⟩ := can
  have dim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := Y) K
  have low := Scheme.IsCurveOver.coheight_le_one (X := Y) (k := K)
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    K (X := Y) dim.le
  have : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have := Scheme.IsSeparated.of_isSeparated (Y ↘ Spec (.of K))
  have bound : -2 ≤ relativeDegree (Y ↘ Spec (.of K)) KY := by
    rw [relativeDegree_eq_two_mul_genus_sub_two
      (Scheme.IsCurveOver.valuativeCriterion_existence K Y) low
      (Scheme.IsCurveOver.isFunctionField (X := Y) (k := K)) closed rep]
    omega
  let q := Y ↘ Spec (.of K)
  have ht : 0 < relativeDegree q (M + F) := by
    let w := fun t : CodimensionOnePoint Y ↦ (q.residueDegree t : ℤ)
    have hw (t : CodimensionOnePoint Y) : 0 < w t := by
      have cl := TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
        low t.property
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (q.residueDegree_ne_zero_of_isClosed cl))
    rw [relativeDegree_apply, ← WeilDivisor.weightedDegree_apply w]
    have h := add_pos_of_pos_of_nonneg (lt_of_le_of_ne mov.1 (ne bad).symm) fixed.1
    exact WeilDivisor.weightedDegree_pos_of_pos (fun t _ ↦ hw t) h.le h.ne'
  refine ⟨scale, _, _, pos, bound, ht, ?_⟩
  rw [← deg, ← relativeDegree_eq_of_linearlyEquivalent K low eq, map_add, map_nsmul,
    nsmul_eq_mul, Nat.cast_sub hp.le, Nat.cast_one]

theorem CurveFormula.reduced (hp : 5 ≤ p) {f : C ⟶ Spec (.of k)} {d : ℤ}
    (h : CurveFormula p f d) (hd : d ≤ 0) : GeometricallyReduced f := by
  by_contra hn
  obtain ⟨s, d', t, hs, hd', ht, eq⟩ := h hn
  have bound := mul_le_mul (show (4 : ℤ) ≤ p - 1 by omega) (show 1 ≤ t by omega)
    (by decide) (by omega)
  have := mul_nonpos_of_nonneg_of_nonpos hs.le hd
  omega

variable [Z.Over (Spec (.of k))]

/-- The zero-boundary case needs only the square of the relative canonical
divisor, its intersection with the pullback of K_C and the square of that pullback. -/
theorem canonical_square (h : RegularSurface k Z) (rel base : SchemeWeilDivisor Z)
    (d : ℤ) (square : h.pairing rel rel = 0) (mixed : h.pairing rel base = -2 * d)
    (vertical : h.pairing base base = 0) :
    h.pairing (rel + base) (rel + base) = -4 * d := by
  simp only [map_add, LinearMap.add_apply, h.pairing_comm base rel,
    square, mixed, vertical]
  ring

/-- Inputs on a smooth Mori fibration Z → C. The nonnegative square comes from
nefness of -K_X and the contraction formulas.
The three identities are for K_Z = K_{Z/C} + g* K_C. -/
structure Ruling (h : RegularSurface k Z) (p : ℕ) (initial : ℤ) where
  C : Scheme.{u}
  f : C ⟶ Spec (.of k)
  g : Z ⟶ C
  smooth : Smooth g
  over : g ≫ f = Z ↘ Spec (.of k)
  rel : SchemeWeilDivisor Z
  base : SchemeWeilDivisor Z
  d : ℤ
  steps : Contractions k initial (h.pairing (rel + base) (rel + base))
  square : h.pairing rel rel = 0
  mixed : h.pairing rel base = -2 * d
  vertical : h.pairing base base = 0
  formula : CurveFormula p f d

theorem Ruling.reduced {h : RegularSurface k Z} {initial : ℤ} (hp : 5 ≤ p)
    (M : Ruling h p initial) (nonneg : 0 ≤ initial) :
    GeometricallyReduced (Z ↘ Spec (.of k)) := by
  have nn := nonneg.trans M.steps.le
  rw [canonical_square h M.rel M.base M.d M.square M.mixed M.vertical] at nn
  have := M.formula.reduced hp (by omega)
  have := M.smooth
  rw [← M.over]
  exact reduced_smooth M.g M.f

variable [X.Over (Spec (.of k))] [ExpChar k p]

/-- The two endpoints of the surface MMP. In the del Pezzo case only normality
after the single Frobenius extension is used from the geometric normality theorem. -/
structure MoriOutput (h : RegularSurface k X) (ω : InvertibleSheaf X) (p : ℕ) [ExpChar k p] where
  Z : Scheme.{u}
  over : Z.Over (Spec (.of k))
  regular : letI := over; RegularSurface k Z
  birational : letI := over
               letI := regular.integral
               letI := h.integral
               X.functionField ≃ₐ[k] Z.functionField
  alternative : letI := over
                IsNormalScheme (pullback (Z ↘ Spec (.of k)) (frobeniusBase k p)) ∨
                  ∃ K : SchemeWeilDivisor X, h.line K = LineBundleClass.mk ω ∧
                    Nonempty (Ruling regular p (h.pairing K K))

theorem MoriOutput.reduced {h : RegularSurface k X} {ω : InvertibleSheaf X}
    (hp : 7 ≤ p) (M : MoriOutput h ω p) (can : IsCanonical k X ω)
    (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyReduced (X ↘ Spec (.of k)) := by
  let _ := M.over
  have := M.regular.integral
  have := h.integral
  apply (reduced_birational M.birational).mpr
  rcases M.alternative with normal | ⟨ruling⟩
  · rw [frobenius_test (show 1 < p by omega)]
    infer_instance
  obtain ⟨_, rep, ⟨r⟩⟩ := ruling
  have serre := h.serreTheory can rep
  exact r.reduced (by omega) (h.square_nonneg_of_serre serre.bounds serre.dual rep nef)

end Surfaces.Red
