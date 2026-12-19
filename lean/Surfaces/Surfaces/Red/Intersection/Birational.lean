/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Theory

/-! # Projection for divisors with contracted components and strict transforms -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red

universe u

open RegularSurface

variable {k : Type u} [Field k] {Y Z : Scheme.{u}} [Y.Over (Spec (.of k))]

/-- A curve whose map factors through a point, allowing a nontrivial residue field. -/
@[expose] def Contracted (f : Y ⟶ Z) (e : CodimensionOnePoint Y) : Prop :=
  ∃ (T : Scheme.{u}) (g : (prime e).subscheme ⟶ T) (j : T ⟶ Z),
    (prime e).subschemeι ≫ f = g ≫ j ∧ ∃ t : T, ∀ y : T, y ⤳ t

theorem Contracted.zero {f : Y ⟶ Z} {e : CodimensionOnePoint Y} (c : Contracted f e)
    {h : RegularSurface k Y} {L : SchemeWeilDivisor Y} {M : LineBundleClass Z}
    (rep : h.line L = pullback f M) : row h e L = 0 := by
  obtain ⟨T, g, j, w, t, ht⟩ := c
  let _ := curveOver k e
  rw [row, h.pairing_eq_degree, rep, intersectionNumber_pullback,
    intersectionNumber_eq_zero_of_eq_comp k _ g j w ht]

variable [Z.Over (Spec (.of k))]

/-- Describe the pushforward on prime cycles by the geometry of their images. -/
inductive PrimeImage (k : Type u) [Field k] {Y Z : Scheme.{u}}
    [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
    (f : Y ⟶ Z) (e : CodimensionOnePoint Y) : SchemeWeilDivisor Z → Prop
  | contracted (c : Contracted f e) : PrimeImage k f e 0
  | strict (s : CodimensionOnePoint Z) (g : (prime e).subscheme ⟶ (prime s).subscheme)
      (over : let _ := curveOver k e
              let _ := curveOver k s
              g.IsOver (Spec (.of k))) (modif : IsModification g)
      (comm : (prime e).subschemeι ≫ f = g ≫ (prime s).subschemeι) :
      PrimeImage k f e (Finsupp.single s 1)

variable {h : RegularSurface k Y} {hZ : RegularSurface k Z}
  {f : Y ⟶ Z} {L : SchemeWeilDivisor Y} {D : SchemeWeilDivisor Z}

theorem PrimeImage.pair {e : CodimensionOnePoint Y} {B : SchemeWeilDivisor Z}
    (im : PrimeImage k f e B) (rep : h.line L = pullback f (hZ.line D)) :
    row h e L = hZ.pairing B D := by
  cases im with
  | contracted c => rw [c.zero rep, map_zero, LinearMap.zero_apply]
  | strict s g over modif comm =>
    let _ := curveOver k e
    let _ := curveOver k s
    have := hZ.prime_curve s
    rw [row, h.pairing_eq_degree, hZ.pairing_eq_degree, rep, intersectionNumber_pullback,
      comm, intersectionNumber_def, ← pullback_comp, Modification.degree k g,
      intersectionNumber_def]

/-- Extend the prime curve formula linearly to all Weil divisors. -/
theorem birational_projection (push : SchemeWeilDivisor Y →ₗ[ℤ] SchemeWeilDivisor Z)
    (images : ∀ e, PrimeImage k f e (push (Finsupp.single e 1)))
    (rep : h.line L = pullback f (hZ.line D)) (B : SchemeWeilDivisor Y) :
    h.pairing B L = hZ.pairing (push B) D := by
  have eq : h.pairing.flip L = (hZ.pairing.flip D).comp push := by
    ext e
    exact (images e).pair rep
  exact DFunLike.congr_fun eq B

end Surfaces.Red
