/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CuspOrder
public import Surfaces.Eff.Powers

/-! # Numerically trivial lines of order two and three on the products
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

variable {k : Type u} [Field k]

theorem order_pull_section {X Y : Scheme.{u}} {π : X ⟶ Y}
    (s : Y ⟶ X) (h : s ≫ π = 𝟙 _) (L : LineBundleClass Y) :
    orderOf (pullback π L) = orderOf L := by
  have inj : Function.Injective (pullbackHom π) :=
    Function.LeftInverse.injective (g := pullback s) fun a ↦ by
      rw [pullbackHom_apply, pullback_comp, h, pullback_id]
  rw [← pullbackHom_apply]
  exact orderOf_injective (pullbackHom π) inj L

namespace Binary

variable (A : Over (Spec (.of k))) (b : k)

@[expose] def zeroSection : A ⟶ A ⊗ (cusp b).obj :=
  lift (𝟙 _) (Over.homMk (A.hom ≫ infinityPoint b) (by
    change (A.hom ≫ infinityPoint b) ≫ ((cusp b).curve ↘ Spec (.of k)) = A.hom
    rw [Category.assoc, infinityPoint_over, Category.comp_id]))

theorem pull_order (L : LineBundleClass A.left) :
    orderOf (pullback (fst A (cusp b).obj).left L) = orderOf L :=
  order_pull_section (zeroSection A b).left
    (congrArg Over.Hom.left (show zeroSection A b ≫ fst _ _ = 𝟙 _ from lift_fst _ _)) L

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem product_order (hp : p = 2 ∨ p = 3) {a : k} (h : (cusp a).Parameters) (s t : k)
    (eq : t ^ 2 = s ^ 3 + a) :
    let Z := ((cusp a).obj ⊗ (cusp b).obj)
    let _ : Z.left.Over (Spec (.of k)) := ⟨Z.hom⟩
    ∃ L : LineBundleClass Z.left, NumTrivial k Z.left L ∧ orderOf L = p := by
  intro Z _
  have : IsProper (Z.left ↘ Spec (.of k)) := by
    change IsProper ((cusp a).obj ⊗ (cusp b).obj).hom
    rw [Over.tensorObj_hom]
    infer_instance
  obtain ⟨M, ord⟩ := cusp_order hp h s t eq
  have o := (pull_order (cusp a).obj b M).trans ord
  exact ⟨_, torsion_numTrivial (Fact.out : p.Prime).pos
    (orderOf_dvd_iff_pow_eq_one.mp o.dvd), o⟩

end Binary

end

end Surfaces.Eff
