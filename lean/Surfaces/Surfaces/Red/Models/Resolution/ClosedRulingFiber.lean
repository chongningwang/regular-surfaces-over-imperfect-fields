/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.RulingFiber
public import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-! # The closed point of the general fiber and the parity argument in §4 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface

universe u

/-- A closed point over a separably closed field has degree a power of the
exponential characteristic, including degree one for a rational point. -/
theorem residueDegree_eq_pow {k : Type u} [Field k] [IsSepClosed k] (p : ℕ) [ExpChar k p]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {x : X}
    (hx : IsClosed {x}) : ∃ n : ℕ, f.residueDegree x = p ^ n := by
  have hn := f.residueDegree_ne_zero_of_isClosed hx
  rw [f.residueDegree_eq_finrank] at hn ⊢
  let _ := Algebra.compHom (X.residueField x)
    ((X.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom)
  have : Module.Finite k (X.residueField x) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hn)
  exact IsPurelyInseparable.finrank_eq_pow k (X.residueField x) p

/-- Away from characteristic two every such closed point has odd degree. -/
theorem residueDegree_odd {k : Type u} [Field k] [IsSepClosed k] {p : ℕ} [ExpChar k p]
    (hp : p ≠ 2) {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {x : X} (hx : IsClosed {x}) : Odd (f.residueDegree x) := by
  obtain ⟨n, eq⟩ := residueDegree_eq_pow p f hx
  rw [eq]
  apply Odd.pow
  rcases expChar_is_prime_or_one k p with prime | rfl
  · exact prime.odd_of_ne_two hp
  · exact odd_one

variable {k : Type u} [Field k] {A B : Model k} {Z : Scheme.{u}} {σ : A.X ⟶ Z}
  {p : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι] {r : Model.CurveRuling A B}
  {R : ExceptionalData A.regular p ι}

/-- The image of the generic point of the prime fiber is closed on the base.
Its residue degree is the factor in the intersection equations. -/
structure ClosedRulingFiber (r : Model.CurveRuling A B) (σ : A.X ⟶ Z)
    (R : ExceptionalData A.regular p ι) where
  dominant : IsDominant (r.onPrime (R.e R.o))
  intersection : ∀ i, row A.regular (R.e i) R.F = ↑(R.b * r.degree (R.e i))
  residualDegree : ℕ
  residualDegree_eq : A.regular.pairing R.F R.V = ↑(R.b * residualDegree)
  outside : ℕ
  fiberDegree : (p - 1) * residualDegree + ((∑ i, R.m i * r.degree (R.e i)) + outside) = 2
  canonical : R.K = A.K
  closed : ∀ i, IsClosed {σ (R.e i : A.X)}
  general : CodimensionOnePoint A.X
  fiber : R.F = Finsupp.single general 1
  pointClosed : IsClosed {r.f (general : A.X)}
  baseDegree : R.b = r.base.residueDegree (r.f (general : A.X))
  fiberOrthogonal : ∀ t, Contracted r.f t → row A.regular t R.F = 0
  W : SchemeWeilDivisor A.X
  effective : 0 ≤ W
  residual : ∀ t ∈ W.support, Contracted r.f t
  offSection : W (R.e R.o) = 0
  formula : ∀ t, row A.regular t (R.K + (p - 1) • R.F + exceptional R.e R.m + W) = 0

/-- Recover both the contraction and the parity used in the numerical proof. -/
def ClosedRulingFiber.toRulingFiber [IsSepClosed k] (I : ClosedRulingFiber r σ R)
    (hp : p ≠ 2) : RulingFiber r σ R :=
  { I with
    fiberVertical := r.contracted_of_closed_image I.general I.pointClosed
    odd := by
      have := r.proper
      have := R.characteristic
      rw [I.baseDegree]
      exact Nat.odd_iff.mp (residueDegree_odd hp r.base I.pointClosed) }

end Surfaces.Red
