/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Mu
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.AdjoinRoot

/-! # The algebra obtained by adjoining a root of a monic binomial

The proofs work in arbitrary characteristic and do not require the
algebra to be reduced.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

noncomputable section

variable {R S k : Type u} [CommRing R] [CommRing S] [CommRing k]

abbrev RootAlgebra (n : ℕ) (h : R) := AdjoinRoot (X ^ n - C h)

namespace RootAlgebra

variable (n : ℕ) (h : R)

abbrev gen : RootAlgebra n h := AdjoinRoot.root _

theorem gen_pow : gen n h ^ n = algebraMap R (RootAlgebra n h) h := by
  have e := AdjoinRoot.eval₂_root (X ^ n - C h)
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at e
  exact e

section

variable [Algebra k R] [Algebra k S] {n h}

@[expose] def lift (f : R →ₐ[k] S) (z : S) (e : z ^ n = f h) :
    RootAlgebra n h →ₐ[k] S :=
  AdjoinRoot.liftAlgHom _ f z (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    exact e)

@[simp] theorem lift_gen (f : R →ₐ[k] S) (z : S) (e : z ^ n = f h) :
    lift f z e (gen n h) = z := AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem lift_base (f : R →ₐ[k] S) (z : S) (e : z ^ n = f h) (a : R) :
    lift f z e (algebraMap R (RootAlgebra n h) a) = f a :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ _

theorem hom_ext {f g : RootAlgebra n h →ₐ[k] S}
    (e : ∀ a : R, f (algebraMap R _ a) = g (algebraMap R _ a))
    (ez : f (gen n h) = g (gen n h)) : f = g :=
  AdjoinRoot.algHom_ext' (AlgHom.ext e) ez

end

variable [Nontrivial R] (hn : 0 < n)

@[expose] def basis : Module.Basis (Fin n) R (RootAlgebra n h) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C h hn.ne')).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]))

theorem basis_apply (i : Fin n) : basis n h hn i = gen n h ^ i.val := by
  rw [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

theorem expand (a : RootAlgebra n h) :
    ∑ i : Fin n, algebraMap R _ ((basis n h hn).repr a i) * gen n h ^ i.val = a := by
  simpa only [basis_apply, Algebra.smul_def] using (basis n h hn).sum_repr a

theorem unique (f : Fin n → R) (a : RootAlgebra n h)
    (e : ∑ i, algebraMap R _ (f i) * gen n h ^ i.val = a) (i : Fin n) :
    (basis n h hn).repr a i = f i := by
  subst a
  simp only [← basis_apply n h hn, ← Algebra.smul_def, map_sum, map_smul,
    Module.Basis.repr_self]
  simp [Finsupp.single_apply]

end RootAlgebra

end

end Surfaces.Eff
