/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Frobenius.Charts
public import Surfaces.Red.Obstruction
public import Surfaces.Red.Mori
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

/-! # Assembly of the regular case of red

The geometric constructions still required are hypotheses in GeometricInputs.
The reduction over a field extension also states the exact transfer hypotheses.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [ExpChar k p]

/-- Alternatives after resolving the normalized reduction and running the MMP
in the numerically trivial case. The section and fiber equations are on the
resolution. In the point case the degree bound is on the final model. -/
inductive TrivialModel (h : RegularSurface k X) (p : ℕ) [ExpChar k p] : Prop
  | point {Z : Scheme.{u}} [Z.Over (Spec (.of k))] (hZ : RegularSurface k Z)
      (A M : SchemeWeilDivisor Z) (big : 0 < hZ.pairing M M) (upper : hZ.pairing A A ≤ 9)
      (resA : 0 ≤ hZ.pairing A (A - (p - 1) • M))
      (resM : 0 ≤ hZ.pairing M (A - (p - 1) • M))
  | curve {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (hY : RegularSurface k Y)
      (σ : Y ⟶ (h.normalizedChange k (frobeniusBase k p)).Y) [IsModification σ]
      (over : σ ≫ (h.normalizedChange k (frobeniusBase k p)).π ≫
        pullback.snd (X ↘ Spec (.of k)) (frobeniusBase k p) = Y ↘ Spec (.of k))
      {ι α : Type u} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
      (R : Resolution hY p ι σ
        (Frobenius.multiple h (h.normalizedChange k (frobeniusBase k p)))) (S : R.Support α)
      (fiber : ∀ i, i ≠ R.o →
        ((RegularSurface.prime (R.e i)).subschemeι ⁻¹'
          (RegularSurface.prime (R.e R.o)).support).Nonempty → Nonempty R.Reducible)

theorem TrivialModel.exclude {h : RegularSurface k X} (hp : 7 ≤ p)
    (M : TrivialModel h p) : False := by
  cases M with
  | point _ A M big upper resA resM =>
    exact delPezzo_obstruction hp A M big upper resA resM
  | curve _ _ _ R S fiber => exact R.exclude hp S fiber

/-- The remaining geometric implications. These are unproved. In particular the
first includes the canonical base-change formula, minimal resolution and the
construction of the section, support and fiber after the MMP. -/
structure GeometricInputs (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) [ExpChar k p] : Prop where
  trivial : 7 ≤ p → ∀ h : RegularSurface k X, ∀ ω : InvertibleSheaf X,
    IsCanonical k X ω → TestDegrees k X ω (· = 0) →
    ¬ IsReduced (pullback (X ↘ Spec (.of k)) (frobeniusBase k p)) → TrivialModel h p
  other : 7 ≤ p → ∀ h : RegularSurface k X, ∀ ω : InvertibleSheaf X,
    IsCanonical k X ω → TestDegrees k X ω (· ≤ 0) → ¬ TestDegrees k X ω (· = 0) →
    Nonempty (MoriOutput h ω p)

theorem reduced_trivial (hp : 7 ≤ p) (h : RegularSurface k X)
    (model : ¬ IsReduced (pullback (X ↘ Spec (.of k)) (frobeniusBase k p)) →
      TrivialModel h p) : GeometricallyReduced (X ↘ Spec (.of k)) := by
  rw [frobenius_test (show 1 < p by omega)]
  exact Classical.byContradiction fun hn ↦ (model hn).exclude hp

theorem GeometricInputs.reduced (inputs : GeometricInputs k X p)
    (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (nef : TestDegrees k X ω (· ≤ 0)) : GeometricallyReduced (X ↘ Spec (.of k)) := by
  by_cases zero : TestDegrees k X ω (· = 0)
  · exact reduced_trivial hp h (inputs.trivial hp h ω can zero)
  obtain ⟨M⟩ := inputs.other hp h ω can nef zero
  exact M.reduced hp can nef

theorem regularCase_of_inputs [CharP k p] (inputs : GeometricInputs k X p) :
    RegularCase k X p := by
  apply regularCase_of_branches k X p RegularSurface.irreducible
  · exact fun hp h ω can zero ↦ reduced_trivial hp h (inputs.trivial hp h ω can zero)
  exact fun hp h ω can nef _ ↦ inputs.reduced hp h ω can nef

/-- For example take K to be a separable closure. Preservation of the surface,
canonical bundle and nefness under extension is an explicit remaining obligation. -/
theorem regularCase_of_extension [CharP k p] {K : Type u} [Field K] [Algebra k K]
    [ExpChar K p]
    (transfer : 7 ≤ p → RegularSurface k X → ∀ ω : InvertibleSheaf X,
      IsCanonical k X ω → TestDegrees k X ω (· ≤ 0) →
      let Y := pullback (X ↘ Spec (.of k)) (Spec.algebraMap k K)
      letI : Y.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
      RegularSurface K Y ∧ ∃ L : InvertibleSheaf Y, IsCanonical K Y L ∧ TestDegrees K Y L (· ≤ 0))
    (inputs : let Y := pullback (X ↘ Spec (.of k)) (Spec.algebraMap k K)
              letI : Y.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
              GeometricInputs K Y p) :
    RegularCase k X p := by
  have red (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X)
      (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
      GeometricallyReduced (X ↘ Spec (.of k)) := by
    obtain ⟨hY, L, cL, nL⟩ := transfer hp h ω can nef
    exact reduced_of_extension (K := K) (show 1 < p by omega) _
      (GeometricInputs.reduced inputs hp hY L cL nL)
  apply regularCase_of_branches k X p RegularSurface.irreducible
  · intro hp h ω can zero
    apply red hp h ω can
    intro C _ _ i _ comm dim
    exact (zero C i comm dim).le
  exact fun hp h ω can nef _ ↦ red hp h ω can nef

/-- Theorem 1.2 over perfect fields, without geometric inputs or any restriction
on the canonical class. -/
theorem integral_perfect [PerfectField k] (h : RegularSurface k X) :
    GeometricallyIntegral (X ↘ Spec (.of k)) := by
  have := h.integral
  exact h.integral_iff_reduced.mpr (geometricallyReduced_of_perfectField _)

omit [ExpChar k p] in
theorem regularCase_perfect [CharP k p] [PerfectField k] : RegularCase k X p := by
  apply regularCase_of_branches k X p RegularSurface.irreducible
  · exact fun _ h _ _ _ ↦ h.integral_iff_reduced.mp (integral_perfect h)
  exact fun _ h _ _ _ _ ↦ h.integral_iff_reduced.mp (integral_perfect h)

end Surfaces.Red
