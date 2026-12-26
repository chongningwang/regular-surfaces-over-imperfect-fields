/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootOrbit
public import Surfaces.Eff.FourModels

/-! # The generic orbit on a binary chart after extending constants -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Binary

open Polynomial

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
  {D : Binary K} {n : ℕ}

/-- The scaled coordinate has precisely the exponent of the acting group. -/
@[expose] def Full (D : Binary K) (n a b : ℕ) : Prop :=
  D.a ≠ 0 ∧ 0 < D.e ∧
    ((n = D.e ∧ a = 1 ∧ b = 0) ∨ (n = D.r ∧ a = 0 ∧ b = 1))

private theorem orbit_root (m : ℕ) (hm : 0 < m) (f : K[X]) (hf : f ≠ 0)
    (i : K[X] →ₐ[K] L) (hi : Function.Injective i) :
    let j := IsScalarTower.toAlgHom K L (Mu.Ring L m)
    ∃ (u : L) (g : RootAlgebra m f →ₐ[K] Mu.Ring L m),
      u ^ m = i f ∧ Function.Injective g ∧
      g (RootAlgebra.gen m f) = (Mu.coord L m).val * j u ∧
      ∀ t, g (algebraMap K[X] _ t) = j (i t) := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (i f) hm
  have ne : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hu
    exact hf (hi (hu.symm.trans (map_zero i).symm))
  obtain ⟨g, h, w⟩ := RootAlgebra.orbit f i hi u hu ne
  exact ⟨u, g, hu, h, w⟩

private theorem swap (D : Binary K) (ha : D.a ≠ 0) :
    let f := C D.a⁻¹ * (X ^ D.r - C D.b)
    ∃ ψ : D.Chart 0 →ₐ[K] RootAlgebra D.e f, Function.Injective ψ ∧
      ψ (D.x 0) = RootAlgebra.gen D.e f ∧ ψ (D.y 0) = algebraMap K[X] _ X := by
  intro f
  let R := RootAlgebra D.e f
  let s := RootAlgebra.gen D.e f
  let t := algebraMap K[X] R X
  have eq : t ^ D.r = aeval s (D.branch 0) := by
    rw [zero, show s ^ D.e = _ from RootAlgebra.gen_pow D.e f]
    have h (c : K) : algebraMap K[X] R (C c) = algebraMap K R c :=
      (IsScalarTower.algebraMap_apply K K[X] R c).symm
    change t ^ D.r = algebraMap K R D.a * algebraMap K[X] R f + algebraMap K R D.b
    simp only [f, t, map_mul, map_sub, map_pow, h]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
  have eq' : D.x 0 ^ D.e = aeval (D.y 0) f := by
    have e := D.equation 0
    rw [zero] at e
    unfold f
    rw [map_mul, map_sub, map_pow, aeval_X, aeval_C, aeval_C, e, add_sub_cancel_right,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  let φ := RootAlgebra.lift (aeval (D.y 0)) (D.x 0) eq'
  let ψ := D.point 0 s t eq
  have id : φ.comp ψ = AlgHom.id K (D.Chart 0) := by
    apply D.point_ext
    · simp [φ, ψ, s]
    · rw [AlgHom.comp_apply, show ψ (D.y 0) = t from D.point_y ..]
      exact (RootAlgebra.lift_base _ _ eq' X).trans (aeval_X _)
  exact ⟨ψ, Function.LeftInverse.injective (g := φ) (fun z ↦ DFunLike.congr_fun id z),
    D.point_x .., D.point_y ..⟩

/-- A field point whose scheme-theoretic orbit detects every chart function. -/
theorem Full.orbit {a b : ℕ} (h : D.Full n a b) (i : K[X] →ₐ[K] L)
    (hi : Function.Injective i) :
    let j := IsScalarTower.toAlgHom K L (Mu.Ring L n)
    ∃ (x : D.Chart 0 →ₐ[K] L) (y : D.Chart 0 →ₐ[K] Mu.Ring L n),
      Function.Injective y ∧
      y (D.x 0) = (Mu.coord L n).val ^ a * j (x (D.x 0)) ∧
      y (D.y 0) = (Mu.coord L n).val ^ b * j (x (D.y 0)) := by
  obtain ⟨ha, he, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · let f := C D.a⁻¹ * (X ^ D.r - C D.b)
    have hf : f ≠ 0 := mul_ne_zero (by simp [ha]) (monic_X_pow_sub_C D.b D.pos.ne').ne_zero
    obtain ⟨u, g, hu, hg, hgen, hbase⟩ := orbit_root D.e he f hf i hi
    obtain ⟨ψ, inj, hx, hy⟩ := swap D ha
    unfold f at g hu hgen hbase
    refine ⟨(RootAlgebra.lift i u hu).comp ψ, g.comp ψ, hg.comp inj, ?_, ?_⟩
    · simp only [AlgHom.comp_apply, hx, hgen, RootAlgebra.lift_gen, pow_one]
    · simp only [AlgHom.comp_apply, hy, hbase, RootAlgebra.lift_base, pow_zero, one_mul]
  · have hf : D.branch 0 ≠ 0 := by
      intro e
      have z := congrArg (fun f : K[X] ↦ f.coeff D.e) e
      simp [branch, coeff_C, he.ne', ha] at z
    obtain ⟨u, g, hu, hg, hgen, hbase⟩ := orbit_root D.r D.pos (D.branch 0) hf i hi
    refine ⟨RootAlgebra.lift i u hu, g, hg, ?_, ?_⟩
    · simp only [x, hbase, RootAlgebra.lift_base, pow_zero, one_mul]
    · simp only [y, hgen, RootAlgebra.lift_gen, pow_one]

end Binary

end Surfaces.Eff
