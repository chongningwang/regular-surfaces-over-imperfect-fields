/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootSingular

/-! # Geometric singularities in the finite chart
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

noncomputable section

namespace Binary

variable {k : Type u} [Field k]

variable (D : Binary k)

theorem singular_polynomial (s t : k) (ht : t ^ D.r = D.a * s ^ D.e + D.b)
    (u : Critical D.e s) (v : Critical D.r t) (Q : Ideal k[X][X])
    (x : C X - C (C s) ∈ Q) (y : X - C (C t) ∈ Q) :
    X ^ D.r - C (D.branch 0) ∈ Q ^ 2 := by
  let φ : k →+* k[X][X] := C.comp C
  have a := u.square φ Q (z := C X) x
  have b := v.square φ Q (z := X) y
  have e : X ^ D.r - C (D.branch 0) =
      X ^ D.r - φ (t ^ D.r) - φ D.a * (C X ^ D.e - φ (s ^ D.e)) := by
    simp only [ht, branch, ↓reduceIte, φ, RingHom.comp_apply, map_mul, map_add, map_pow]
    ring
  rw [e]
  exact Ideal.sub_mem _ b (Ideal.mul_mem_left _ _ a)

theorem singular (f : D.Chart 0 →ₐ[k] k) (p : Spec (.of k))
    (u : Critical D.e (f (D.x 0))) (v : Critical D.r (f (D.y 0))) :
    ¬ IsRegularLocalRing (D.affine 0 |>.presheaf.stalk
      (Spec.map (CommRingCat.ofHom f.toRingHom) p)) := by
  let z := Spec.map (CommRingCat.ofHom f.toRingHom) p
  apply mt (isRegularLocalRing_stalk_Spec_iff (.of (D.Chart 0)) z).mp
  let F := X ^ D.r - C (D.branch 0)
  have nz : F ≠ 0 := (monic_X_pow_sub_C (D.branch 0) D.pos.ne').ne_zero
  refine @singular_equation _ _ _ _ F z.asIdeal z.isPrime nz ?_
  have h := D.relation 0 f
  rw [D.zero] at h
  apply D.singular_polynomial _ _ h u v
  · change f (D.x 0 - algebraMap k _ (f (D.x 0))) ∈ p.asIdeal
    simp
  · change f (D.y 0 - algebraMap k _ (f (D.y 0))) ∈ p.asIdeal
    simp

end Binary

end

end Surfaces.Eff
