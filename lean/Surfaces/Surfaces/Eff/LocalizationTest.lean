/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Statements

/-! # Recognizing a standard open from its relative functor of points
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

theorem localization_test (f : A →ₐ[k] B) (x : A) (h : IsUnit (f x))
    (test : ∀ {R : Type u} [CommRing R] [Algebra k R] (g : A →ₐ[k] R), IsUnit (g x) →
      ∃! u : B →ₐ[k] R, u.comp f = g) :
    let _ := f.toRingHom.toAlgebra
    IsLocalization.Away x B := by
  let C := Localization.Away x
  let i := Algebra.algHom k A C
  let p : C →ₐ[k] B := IsLocalization.Away.liftAlgHom x h
  have pi : p.comp i = f := by
    ext a
    change p (algebraMap A C a) = f a
    unfold p
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  obtain ⟨q, qf, -⟩ := test i (IsLocalization.Away.algebraMap_isUnit _)
  have pq : p.comp q = AlgHom.id k B :=
    (test f h).unique (by rw [AlgHom.comp_assoc, qf, pi]) rfl
  let _ := f.toRingHom.toAlgebra
  apply IsLocalization.Away.mk x h
  · intro b
    obtain ⟨n, a, eq⟩ := IsLocalization.Away.surj x (q b)
    have e := congrArg p eq
    change p (q b * i x ^ n) = p (i a) at e
    rw [map_mul, map_pow, ← AlgHom.comp_apply, pq, AlgHom.id_apply,
      ← AlgHom.comp_apply, ← AlgHom.comp_apply, pi] at e
    exact ⟨n, a, e⟩
  · intro a b eq
    apply IsLocalization.Away.exists_of_eq (S := C)
    change i a = i b
    rw [← qf]
    exact congrArg q (show f a = f b from eq)

end Surfaces.Eff
