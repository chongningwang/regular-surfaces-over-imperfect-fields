/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryOverlap

/-! # Scaling a coordinate on the two charts of a binary cover
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

/-- Nonnegative weights preserving both monomials in the affine equation.
The sum of the weights gives the weight of the ambient volume form. -/
structure Binary.Scaling {k : Type u} (D : Binary k) (n : ℕ) where
  wx : ℕ
  wy : ℕ
  sum : wx + wy = 1
  xpow : n ∣ wx * D.e
  ypow : n ∣ wy * D.r

open Polynomial

noncomputable section

namespace Binary.Scaling

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {D : Binary k} {n : ℕ} (w : Scaling D n) (i : Fin 2)

@[expose] def α (s : Rˣ) : Rˣ := if i = 0 then s ^ w.wx else (s ^ w.wx)⁻¹

@[expose] def β (s : Rˣ) : Rˣ :=
  if i = 0 then s ^ w.wy else (s ^ w.wx)⁻¹ ^ D.d * s ^ w.wy

omit [CommRing k] [Algebra k R] in
theorem determinant (s : Rˣ) : w.α 0 s * w.β 0 s = s := by
  simp [α, β, ← pow_add, w.sum]

omit [CommRing k] [Algebra k R] in
theorem powers {s : Rˣ} (h : s ^ n = 1) :
    (s ^ w.wx) ^ D.e = 1 ∧ (s ^ w.wy) ^ D.r = 1 := by
  rw [← pow_mul, ← pow_mul]
  obtain ⟨a, ha⟩ := w.xpow
  obtain ⟨b, hb⟩ := w.ypow
  rw [ha, hb, pow_mul, pow_mul, h, one_pow, one_pow]
  exact ⟨rfl, rfl⟩

theorem preserves {s : Rˣ} (h : s ^ n = 1) (f : D.Chart i →ₐ[k] R) :
    ((w.β i s).val * f (D.y i)) ^ D.r =
      aeval ((w.α i s).val * f (D.x i)) (D.branch i) := by
  obtain ⟨hx, hy⟩ := w.powers h
  rw [mul_pow, ← Units.val_pow_eq_pow_val, D.relation]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [β, α, ite_true, hy, Units.val_one, one_mul, zero, mul_pow,
      ← Units.val_pow_eq_pow_val, hx]
  · have eq : ((s ^ w.wx)⁻¹) ^ (D.r * D.d - D.e) = ((s ^ w.wx)⁻¹) ^ (D.r * D.d) := by
      have p := pow_add (s ^ w.wx)⁻¹ (D.r * D.d - D.e) D.e
      rw [Nat.sub_add_cancel D.he, inv_pow, inv_pow, inv_pow, hx, inv_one, mul_one] at p
      simpa only [inv_pow] using p.symm
    simp only [β, α, one_ne_zero, ite_false, mul_pow, hy, mul_one, ← pow_mul,
      Nat.mul_comm D.d D.r, infinity, ← Units.val_pow_eq_pow_val, eq]
    ring

@[expose] def move (s : Rˣ) (h : s ^ n = 1) (f : D.Chart i →ₐ[k] R) : D.Chart i →ₐ[k] R :=
  D.point i ((w.α i s).val * f (D.x i)) ((w.β i s).val * f (D.y i)) (w.preserves i h f)

@[simp] theorem move_x (s : Rˣ) (h : s ^ n = 1) (f : D.Chart i →ₐ[k] R) :
    w.move i s h f (D.x i) = (w.α i s).val * f (D.x i) := by simp [move]

@[simp] theorem move_y (s : Rˣ) (h : s ^ n = 1) (f : D.Chart i →ₐ[k] R) :
    w.move i s h f (D.y i) = (w.β i s).val * f (D.y i) := by simp [move]

theorem move_one (f : D.Chart i →ₐ[k] R) : w.move i 1 (one_pow _) f = f := by
  apply D.point_ext <;> simp [α, β]

theorem move_mul (s t : Rˣ) (h : s ^ n = 1) (g : t ^ n = 1) (f : D.Chart i →ₐ[k] R) :
    w.move i (s * t) (by rw [mul_pow, h, g, one_mul]) f =
      w.move i s h (w.move i t g f) := by
  apply D.point_ext <;> by_cases hi : i = 0 <;> simp [α, β, hi, mul_pow] <;> ring

theorem move_comp (s : Rˣ) (h : s ^ n = 1) (f : D.Chart i →ₐ[k] R) (g : R →ₐ[k] S) :
    g.comp (w.move i s h f) =
      w.move i (Units.map g.toMonoidHom s) (by rw [← map_pow, h, map_one]) (g.comp f) := by
  apply D.point_ext <;> simp only [AlgHom.comp_apply, move_x, move_y, map_mul]
  · have e : w.α i (Units.map g.toMonoidHom s) = Units.map g.toMonoidHom (w.α i s) := by
      by_cases hi : i = 0 <;> simp [α, hi]
    rw [e]
    rfl
  · have e : w.β i (Units.map g.toMonoidHom s) = Units.map g.toMonoidHom (w.β i s) := by
      by_cases hi : i = 0 <;> simp [β, hi]
    rw [e]
    rfl

end Binary.Scaling

end

end Surfaces.Eff
