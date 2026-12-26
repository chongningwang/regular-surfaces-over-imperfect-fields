/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootAlgebra

/-! # Schematic density of the orbit of a generic nonzero root

The n powers of the universal coordinate remain a basis in characteristic
dividing n. This argument keeps the full group algebra, including nilpotents.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

open Polynomial

namespace Mu

variable {n : ℕ} {L : Type u} [Field L]

theorem coord_pow (L : Type u) [Field L] (n : ℕ) :
    (coord L n).val ^ n = 1 := by
  have h := pow_orderOf_eq_one (coord L n)
  rw [coord_order] at h
  rw [← Units.val_pow_eq_pow_val, h, Units.val_one]

theorem independent (a : Fin n → L)
    (e : ∑ i, algebraMap L (Ring L n) (a i) * (coord L n).val ^ i.val = 0) :
    ∀ i, a i = 0 := by
  let m (i : Fin n) := Multiplicative.ofAdd (i.val : ZMod n)
  have inj : Function.Injective m := by
    intro i j h
    have f := congrArg (fun t ↦ (Multiplicative.toAdd t).val) h
    apply Fin.ext
    change (i.val : ZMod n).val = (j.val : ZMod n).val at f
    simpa only [ZMod.val_natCast_of_lt i.isLt,
      ZMod.val_natCast_of_lt j.isLt] using f
  have val (i : Fin n) :
      algebraMap L (Ring L n) (a i) * (coord L n).val ^ i.val =
        MonoidAlgebra.single (m i) (a i) := by
    change MonoidAlgebra.single 1 (a i) *
      (MonoidAlgebra.of L _ (Multiplicative.ofAdd (1 : ZMod n))) ^ i.val = _
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
    change MonoidAlgebra.single 1 (a i) * MonoidAlgebra.single (m i) 1 = _
    rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
  simp_rw [val] at e
  intro i
  have h := congrArg (fun r : Ring L n ↦ r.coeff (m i)) e
  simpa [MonoidAlgebra.coeff_sum, Finsupp.single_apply,
    inj.eq_iff] using h

end Mu

namespace RootAlgebra

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]

/-- Evaluate the distinguished root at u times the universal root of unity. -/
theorem orbit (h : K[X]) (i : K[X] →ₐ[K] L) (inj : Function.Injective i)
    (u : L) (hu : u ^ n = i h) (ne : u ≠ 0) :
    let j := IsScalarTower.toAlgHom K L (Mu.Ring L n)
    ∃ g : RootAlgebra n h →ₐ[K] Mu.Ring L n, Function.Injective g ∧
      g (gen n h) = (Mu.coord L n).val * j u ∧
      ∀ t, g (algebraMap K[X] _ t) = j (i t) := by
  intro j
  let s := (Mu.coord L n).val
  have eq : (s * j u) ^ n = (j.comp i) h := by
    rw [mul_pow, ← map_pow, hu, Mu.coord_pow, one_mul]
    rfl
  let g := lift (j.comp i) _ eq
  refine ⟨g, ?_, lift_gen .., fun t ↦ lift_base ..⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  let a := (basis n h (NeZero.pos n)).repr x
  have e := congrArg g (expand n h (NeZero.pos n) x)
  have z : ∀ t : Fin n, i (a t) * u ^ t.val = 0 := by
    apply Mu.independent (n := n) (fun t ↦ i (a t) * u ^ t.val)
    rw [hx, map_sum] at e
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro t _
    change j (i (a t) * u ^ t.val) * s ^ t.val = _
    rw [map_mul, map_pow, map_mul g, map_pow g, show g (gen n h) = _ from lift_gen ..,
      show g (algebraMap K[X] _ (a t)) = j (i (a t)) from lift_base .., mul_pow]
    ring
  apply (basis n h (NeZero.pos n)).repr.injective
  apply Finsupp.ext
  intro t
  rw [map_zero, Finsupp.zero_apply]
  apply inj
  rw [map_zero]
  exact (mul_eq_zero.mp (z t)).resolve_right (pow_ne_zero _ ne)

end RootAlgebra

end Surfaces.Eff
