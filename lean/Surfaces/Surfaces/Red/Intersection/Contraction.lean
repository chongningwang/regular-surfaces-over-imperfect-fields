/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Fiber
public import Surfaces.Red.Intersection.Birational
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic

/-! # Change of the canonical square under a contraction -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {Y Z T : Scheme.{u}} [Y.Over (Spec (.of k))]

open RegularSurface

theorem exceptional_self (h : RegularSurface k Y) (e : CodimensionOnePoint Y)
    (he : (prime e).IsExceptionalCurveOfFirstKind) :
    h.entry e e = -weight k e := by
  let _ := curveOver k e
  exact he.intersectionNumber_self k

theorem row_contracted (h : RegularSurface k Y) (e : CodimensionOnePoint Y)
    (f : Y ⟶ Z) (g : (prime e).subscheme ⟶ T) (j : T ⟶ Z)
    (w : (prime e).subschemeι ≫ f = g ≫ j) {t : T} (ht : ∀ y : T, y ⤳ t)
    (L : SchemeWeilDivisor Y) (M : LineBundleClass Z) (rep : h.line L = pullback f M) :
    row h e L = 0 := by
  exact Contracted.zero (f := f) (e := e) ⟨T, g, j, w, t, ht⟩ rep

/-- Given the canonical pullback formula K_Y = L + E and L.E = 0, the loss
in the square is exactly the degree of the constant field of E. -/
theorem blowup_square (h : RegularSurface k Y) (e : CodimensionOnePoint Y)
    (he : (prime e).IsExceptionalCurveOfFirstKind)
    (L : SchemeWeilDivisor Y) (ortho : row h e L = 0) :
    let K := L + Finsupp.single e 1
    h.pairing K K = h.pairing L L - weight k e := by
  intro K
  unfold row at ortho
  simp only [K, map_add, LinearMap.add_apply, h.pairing_comm L (Finsupp.single e 1),
    ortho, h.pairing_single, one_mul, exceptional_self h e he, add_zero, zero_add, sub_eq_add_neg]

/-- Numerical record of the canonical squares in a sequence of contractions.
At each step the square on the next model equals that of its pullback L. -/
inductive Contractions (k : Type u) [Field k] : ℤ → ℤ → Prop
  | refl (n) : Contractions k n n
  | step {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (h : RegularSurface k Y)
      (e : CodimensionOnePoint Y) (he : (prime e).IsExceptionalCurveOfFirstKind)
      {Z : Scheme.{u}} [Z.Over (Spec (.of k))] (hZ : RegularSurface k Z)
      (f : Y ⟶ Z) (c : Contracted f e)
      (push : SchemeWeilDivisor Y →ₗ[ℤ] SchemeWeilDivisor Z)
      (images : ∀ i, PrimeImage k f i (push (Finsupp.single i 1)))
      (L : SchemeWeilDivisor Y) (D : SchemeWeilDivisor Z)
      (rep : h.line L = pullback f (hZ.line D)) (image_eq : push L = D) {n : ℤ}
      (next : Contractions k (hZ.pairing D D) n) :
      Contractions k (h.pairing (L + Finsupp.single e 1) (L + Finsupp.single e 1)) n

theorem Contractions.le {m n : ℤ} (steps : Contractions k m n) : m ≤ n := by
  induction steps with
  | refl => exact le_rfl
  | step h e he hZ f c push images L D rep image_eq _ ih =>
    rw [blowup_square h e he L (c.zero rep), birational_projection push images rep L, image_eq]
    exact (sub_le_self _ (Int.natCast_nonneg _)).trans ih

end Surfaces.Red
