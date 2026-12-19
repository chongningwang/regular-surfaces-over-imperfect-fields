/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CaseA
public import Surfaces.Eff.CaseC
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Effective nonvanishing and the uniform canonical exponent

The same geometric inputs handle all fields of a fixed positive
characteristic, including the finite extension of constants in the
uniform corollary. Characteristic zero uses only the smooth case.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

/-- The three smooth classification inputs are restricted to algebraic closures. -/
structure MainInputs (p : ℕ) [Fact p.Prime] : Prop extends NonnormalInputs.{u} p where
  classification : ∀ (k : Type u) [Field k] [CharP k p], SmoothClassification (AlgebraicClosure k)
  ruling : ∀ (k : Type u) [Field k] [CharP k p], RuledClassification (AlgebraicClosure k)
  euler : ∀ (k : Type u) [Field k] [CharP k p], RationalEuler (AlgebraicClosure k)

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {p : ℕ}

theorem SurfaceGeometry.resolutionExists [IsAlgClosed k] (th : SurfaceGeometry k) :
    ResolutionExists k := by
  intro Z _ _ β _ dim amp
  let _ : Z.Over (Spec (.of k)) := ⟨β⟩
  have : IsProper (Z ↘ Spec (.of k)) := inferInstanceAs (IsProper β)
  exact th.resolve dim amp (Z.baseRingToGlobalSections_bijective_of_isIntegrallyClosedIn k
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed)

theorem NonnormalInputs.normal [Fact p.Prime] [CharP k p] (th : NonnormalInputs.{u} p) :
    ResolutionInputs k (AlgebraicClosure k) := by
  have g := th.geometry (AlgebraicClosure k)
  exact ⟨g.resolutionExists, th.eliminate k, g.canonical, th.change k _, g.program.restrict⟩

/-- Eff, Theorem `thm:main`. No assumption on the imperfection degree. -/
theorem main_theorem [Fact p.Prime] [CharP k p] (th : MainInputs.{u} p) :
    MainTheorem k X p := by
  intro _ h ω can test
  have num := (numTrivial_mk ω).mpr test
  refine ⟨caseA th.normal (th.ruling k) (th.euler k) (th.classification k) h can num,
    caseB th.toSurfaceInputs h can num, fun nn alb ↦ ?_⟩
  obtain ⟨pow, large⟩ := caseC th.toNonnormalInputs h can num nn alb num
  exact ⟨large, fun _ ↦ pow⟩

/-- Eff, Corollary `cor:uniform-bound` in every characteristic.
The two inputs in characteristic zero are needed only over finite extensions
of constants of the original surface. -/
theorem uniform_bound [CharP k p] (pos : ∀ [Fact p.Prime], MainInputs.{u} p)
    (zero : p = 0 → ∀ (F : Type u) [Field F] [Algebra k F] [FiniteDimensional k F],
      CanonicalBaseChange F (AlgebraicClosure F) ∧ SmoothClassification (AlgebraicClosure F)) :
    UniformBound k X p := by
  apply uniform_of_main
  · intro hp F _ _ _ _ _
    have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right hp.ne'⟩
    exact main_theorem pos
  intro hp F _ _ _ _ _ h ω can num
  have : CharP F 0 := hp ▸ inferInstanceAs (CharP F p)
  have := CharP.charP_to_charZero F
  exact casePerfect (zero hp F).1 (zero hp F).2 h can num

theorem uniform_positive [Fact p.Prime] [CharP k p] (th : MainInputs.{u} p) :
    UniformBound k X p :=
  uniform_bound (fun [_] ↦ th) (fun e ↦ ((Fact.out : p.Prime).ne_zero e).elim)

theorem uniform_zero [CharZero k]
    (th : ∀ (F : Type u) [Field F] [Algebra k F] [FiniteDimensional k F],
      CanonicalBaseChange F (AlgebraicClosure F) ∧ SmoothClassification (AlgebraicClosure F)) :
    UniformBound k X 0 :=
  uniform_bound (fun [impossible : Fact (Nat.Prime 0)] ↦ (Nat.not_prime_zero impossible.out).elim)
    (fun _ ↦ th)

end Surfaces.Eff
