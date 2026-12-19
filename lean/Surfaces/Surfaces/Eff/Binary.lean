/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootAlgebra

/-! # Binary covers of the projective line

The first chart is y^r = a x^e + b. On the second chart put t = 1/x
and z = y/x^d. The numerical condition d(r−1) = 2 is shared by plane
cubics and the weighted quartic.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

/-- The parameters of a binary cover, allowing a missing leading term. -/
structure Binary (k : Type u) where
  a : k
  b : k
  r : ℕ
  d : ℕ
  e : ℕ
  hr : 1 < r
  genus : (r - 1) * d = 2
  he : e ≤ r * d

open Polynomial

noncomputable section

namespace Binary

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
  (D : Binary k) (i : Fin 2)

omit [CommRing k] in
theorem pos : 0 < D.r := Nat.zero_lt_of_lt D.hr

omit [CommRing k] in
theorem d_pos : 0 < D.d := by
  by_contra! h
  have e := D.genus
  rw [Nat.eq_zero_of_le_zero h, mul_zero] at e
  contradiction

omit [CommRing k] in
theorem rd : D.r * D.d = D.d + 2 := by
  have e := D.genus
  rw [Nat.sub_mul, one_mul] at e
  omega

@[expose] def branch : k[X] :=
  if i = 0 then C D.a * X ^ D.e + C D.b
  else C D.a * X ^ (D.r * D.d - D.e) + C D.b * X ^ (D.r * D.d)

@[simp] theorem zero (s : S) :
    aeval s (D.branch 0) = algebraMap k S D.a * s ^ D.e + algebraMap k S D.b := by
  simp [branch]

@[simp] theorem infinity (s : S) :
    aeval s (D.branch 1) = algebraMap k S D.a * s ^ (D.r * D.d - D.e) +
      algebraMap k S D.b * s ^ (D.r * D.d) := by
  simp [branch]

abbrev Chart := RootAlgebra D.r (D.branch i)

abbrev x : D.Chart i := algebraMap k[X] _ X

abbrev y : D.Chart i := RootAlgebra.gen D.r (D.branch i)

theorem x_eval (f : k[X]) : aeval (D.x i) f = algebraMap k[X] _ f := by
  have e : aeval (D.x i) = AdjoinRoot.ofAlgHom k (X ^ D.r - C (D.branch i)) :=
    Polynomial.algHom_ext (by rw [aeval_X]; rfl)
  rw [e]
  rfl

theorem equation : D.y i ^ D.r = aeval (D.x i) (D.branch i) := by
  rw [D.x_eval]
  exact RootAlgebra.gen_pow _ _

@[expose] def point (s t : S) (h : t ^ D.r = aeval s (D.branch i)) :
    D.Chart i →ₐ[k] S := RootAlgebra.lift (aeval s) t h

@[simp] theorem point_x (s t : S) (h : t ^ D.r = aeval s (D.branch i)) :
    D.point i s t h (D.x i) = s := by
  rw [point, x, RootAlgebra.lift_base, aeval_X]

@[simp] theorem point_y (s t : S) (h : t ^ D.r = aeval s (D.branch i)) :
    D.point i s t h (D.y i) = t := RootAlgebra.lift_gen _ _ _

theorem point_ext {f g : D.Chart i →ₐ[k] S} (hx : f (D.x i) = g (D.x i))
    (hy : f (D.y i) = g (D.y i)) : f = g := by
  exact AdjoinRoot.algHom_ext' (Polynomial.algHom_ext hx) hy

theorem relation (f : D.Chart i →ₐ[k] S) :
    f (D.y i) ^ D.r = aeval (f (D.x i)) (D.branch i) := by
  rw [← map_pow, D.equation, aeval_algHom_apply f]

end Binary

end

end Surfaces.Eff
