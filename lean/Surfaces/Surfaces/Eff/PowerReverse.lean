/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlbaneseDimension
public import Mathlib.FieldTheory.PurelyInseparable.Exponent

/-! # Reversing a finite purely inseparable extension

An iterate of the absolute Frobenius factors through the base change
in both directions. The inverse on points comes from an actual scheme
morphism over the reverse map of fields.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {X Y S T : Scheme.{u}} {p : ℕ} [Fact p.Prime]

noncomputable def absolutePower (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (z : (p : Γ(X, ⊤)) = 0) : ℕ → (X ⟶ X)
  | 0 => 𝟙 _
  | n + 1 => absolutePower X p z n ≫ X.frobenius p z

theorem absolutePower_apply (z : (p : Γ(X, ⊤)) = 0) (n : ℕ) (x : X) :
    absolutePower X p z n x = x := by
  induction n with
  | zero => rw [absolutePower]; rfl
  | succ n ih => rw [absolutePower, Scheme.Hom.comp_apply, Scheme.frobenius_apply, ih]

theorem absolutePower_naturality (z : (p : Γ(X, ⊤)) = 0) (w : (p : Γ(Y, ⊤)) = 0)
    (n : ℕ) (f : X ⟶ Y) :
    absolutePower X p z n ≫ f = f ≫ absolutePower Y p w n := by
  induction n with
  | zero => rw [absolutePower, absolutePower, Category.id_comp, Category.comp_id]
  | succ n ih =>
    simp only [absolutePower]
    rw [Category.assoc, Scheme.frobenius_naturality z w f,
      ← Category.assoc, ih, Category.assoc]

variable {k F : Type u} [Field k] [Field F] [CharP k p]

theorem absolutePower_spec (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) :
    Spec.map (CommRingCat.ofHom (iterateFrobenius k p n)) =
      absolutePower _ p (characteristic k p) n := by
  induction n with
  | zero =>
    have h : CommRingCat.ofHom (iterateFrobenius k p 0) = 𝟙 (CommRingCat.of k) := by
      ext x
      change x ^ p ^ 0 = x
      simp
    rw [h, Spec.map_id, absolutePower]
  | succ n ih =>
    let f : CommRingCat.of k ⟶ CommRingCat.of k := CommRingCat.ofHom
      (TauCeti.powRingHom k p (CharP.cast_eq_zero k p))
    have h : CommRingCat.ofHom (iterateFrobenius k p (n+1)) =
        f ≫ CommRingCat.ofHom (iterateFrobenius k p n) := by
      ext x
      change x ^ p ^ (n+1) =
        (TauCeti.powRingHom k p (CharP.cast_eq_zero k p) x) ^ p ^ n
      rw [TauCeti.powRingHom_apply, pow_succ' p, pow_mul]
    have eq : Spec.map f = (Spec (.of k)).frobenius p (characteristic k p) :=
      Scheme.Spec_map_powRingHom (.of k) (CharP.cast_eq_zero k p)
    rw [h, Spec.map_comp, ih, eq, absolutePower]

theorem reverse_field [Algebra k F] [IsPurelyInseparable k F] [FiniteDimensional k F]
    [CharP F p] :
    ∃ (u : Spec (.of k) ⟶ Spec (.of F)) (n : ℕ),
      u ≫ Spec.algebraMap k F = absolutePower _ p (characteristic k p) n ∧
      Spec.algebraMap k F ≫ u = absolutePower _ p (characteristic F p) n := by
  let n := IsPurelyInseparable.exponent k F
  let v := IsPurelyInseparable.iterateFrobenius k F p le_rfl
  refine ⟨Spec.map (CommRingCat.ofHom v), n, ?_, ?_⟩
  · rw [← absolutePower_spec, Spec.algebraMap, ← Spec.map_comp]
    congr 1
    ext x
    exact IsPurelyInseparable.iterateFrobenius_algebraMap F p le_rfl x
  · rw [← absolutePower_spec, Spec.algebraMap, ← Spec.map_comp]
    congr 1
    ext x
    exact IsPurelyInseparable.algebraMap_iterateFrobenius k p le_rfl x

theorem reverse_square {f : Y ⟶ X} {g : Y ⟶ T} {π : X ⟶ S} {v : T ⟶ S}
    (sq : IsPullback f g π v) (u : S ⟶ T) {n : ℕ} {z : (p : Γ(S, ⊤)) = 0}
    {w : (p : Γ(T, ⊤)) = 0} (uv : u ≫ v = absolutePower S p z n)
    (vu : v ≫ u = absolutePower T p w n) :
    ∃ r : X ⟶ Y, r ≫ g = π ≫ u ∧ (∀ x, f (r x) = x) ∧ ∀ y, r (f y) = y := by
  have xz := Scheme.natCast_eq_zero_of_hom π z
  have yw := Scheme.natCast_eq_zero_of_hom g w
  let r := sq.lift (absolutePower X p xz n) (π ≫ u) (by
    rw [Category.assoc, uv, absolutePower_naturality xz z])
  have rf : r ≫ f = absolutePower X p xz n := sq.lift_fst ..
  have rg : r ≫ g = π ≫ u := sq.lift_snd ..
  have fr : f ≫ r = absolutePower Y p yw n := by
    apply sq.hom_ext
    · rw [Category.assoc, rf, absolutePower_naturality yw xz]
    rw [Category.assoc, rg, ← Category.assoc, sq.w, Category.assoc, vu,
      absolutePower_naturality yw w]
  exact ⟨r, rg, fun x ↦ (congrArg (fun l : X ⟶ X ↦ l x) rf).trans
    (absolutePower_apply xz n x), fun y ↦ (congrArg (fun l : Y ⟶ Y ↦ l y) fr).trans
      (absolutePower_apply yw n y)⟩

end Surfaces.Eff
