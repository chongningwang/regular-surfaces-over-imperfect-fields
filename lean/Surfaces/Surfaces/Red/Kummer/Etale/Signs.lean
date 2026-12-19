/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Etale.SmallSite
public import TauCeti.AlgebraicGeometry.Sites.Small
public import Mathlib.Data.ZMod.Basic

/-! # Square roots of unity are locally signs -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

namespace Surfaces.Red.Kummer

universe u

private theorem sign_of_square {R : Type*} [CommRing R] [IsLocalRing R] (h : IsUnit (2 : R))
    (a : R) (ha : a * a = 1) : a = 1 ∨ a = -1 := by
  have zero : (1 + a) * (1 - a) = 0 := by
    rw [add_mul, one_mul, mul_sub, mul_one, ha]
    abel
  have aux : IsUnit ((1 + a) + (1 - a)) := by
    rw [show (1 + a) + (1 - a) = 2 by ring]
    exact h
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add aux with hu | hu
  · exact .inl (sub_eq_zero.mp (hu.mul_right_eq_zero.mp zero)).symm
  · exact .inr (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (hu.mul_left_eq_zero.mp zero)))

private theorem restrict_of_germ {X : Scheme.{u}} (x : X) (a b : Γ(X, ⊤))
    (e : X.presheaf.germ ⊤ x trivial a = X.presheaf.germ ⊤ x trivial b) :
    ∃ V : X.Opens, x ∈ V ∧ V.ι.appTop a = V.ι.appTop b := by
  obtain ⟨V, hx, i, j, h⟩ := X.presheaf.germ_eq x trivial trivial a b e
  have eq : j = i := Subsingleton.elim _ _
  subst j
  refine ⟨V, hx, ?_⟩
  rw [Scheme.Opens.ι_appTop]
  have aux (W : X.Opens) (e : W = V) (k : W ⟶ ⊤) :
      X.presheaf.map k.op a = X.presheaf.map k.op b := by
    subst W
    rw [Subsingleton.elim k i]
    exact h
  exact aux _ (Scheme.Opens.ι_image_top (X := X) V) _

/-- Even on a nonreduced scheme the two signs are Zariski locally exhaustive. -/
theorem locally_sign {X : Scheme.{u}} (h : IsUnit (2 : Γ(X, ⊤)))
    (a : Γ(X, ⊤)) (ha : a * a = 1) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ (V.ι.appTop a = 1 ∨ V.ι.appTop a = -1) := by
  let g := (X.presheaf.germ ⊤ x trivial).hom
  have hh : IsUnit (2 : X.presheaf.stalk x) := by
    have he := h.map g
    rw [map_ofNat] at he
    exact he
  rcases sign_of_square hh (g a) (by rw [← map_mul, ha, map_one]) with e | e
  · obtain ⟨V, hx, eq⟩ := restrict_of_germ x a 1 (e.trans (map_one g).symm)
    exact ⟨V, hx, .inl (eq.trans (map_one V.ι.appTop.hom))⟩
  · obtain ⟨V, hx, eq⟩ := restrict_of_germ x a (-1) (e.trans (by simp))
    exact ⟨V, hx, .inr (eq.trans (by simp))⟩

/-- The constant coefficient group, lifted to the universe of the cohomology sheaves. -/
abbrev ModTwo := AddCommGrpCat.of (ULift.{u + 1} (ZMod 2))

/-- The nonzero residue class acts by the negative unit. -/
@[expose] def signHom (R : Type u) [CommRing R] : ModTwo.{u} →+ ULift.{u + 1} (Additive Rˣ) where
  toFun m := ULift.up (Additive.ofMul (if m.down = 0 then 1 else -1))
  map_zero' := by apply ULift.ext; simp
  map_add' := by
    rintro ⟨m⟩ ⟨n⟩
    apply ULift.ext
    apply Additive.toMul.injective
    fin_cases m <;> fin_cases n <;> simp +decide

theorem sign_injective {R : Type u} [CommRing R] [Nontrivial R] (h : IsUnit (2 : R)) :
    Function.Injective (signHom R) := by
  have ne : (1 : Rˣ) ≠ -1 := by
    intro he
    have e : (1 : R) = -1 := congrArg Units.val he
    exact h.ne_zero (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp e)
  rintro ⟨m⟩ ⟨n⟩ he
  have eq := congrArg (fun x ↦ Additive.toMul x.down) he
  fin_cases m <;> fin_cases n <;> simp +decide [signHom, ne, Ne.symm ne] at eq ⊢

theorem sign_square {R : Type u} [CommRing R] (m : ModTwo.{u}) :
    signHom R m + signHom R m = 0 := by
  rw [← map_add]
  have h : m + m = 0 := by
    obtain ⟨m⟩ := m
    fin_cases m <;> apply ULift.ext <;> decide
  rw [h, map_zero]

theorem two_pullback {X S : Scheme.{u}} (f : X ⟶ S) (h : IsUnit (2 : Γ(S, ⊤))) :
    IsUnit (2 : Γ(X, ⊤)) := by
  have ht := h.map f.appTop.hom
  rw [map_ofNat] at ht
  exact ht

end Surfaces.Red.Kummer
