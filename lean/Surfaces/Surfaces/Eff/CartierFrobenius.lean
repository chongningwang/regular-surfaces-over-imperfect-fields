/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CartierLayer
public import TauCeti.AlgebraicGeometry.Frobenius.Basic

/-! # Frobenius and a thickened Cartier divisor

A trivial conormal line persists after multiplying an effective Cartier
divisor by the characteristic, including for nonreduced divisors.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData} {p : ℕ} [Fact p.Prime]

theorem frobenius_cartier (e : I.IsEffectiveCartier) (zero : (p : Γ(X, ⊤)) = 0) :
    I.comap (X.frobenius p zero) = I ^ p := by
  choose U mem a reg eq using (isEffectiveCartier_iff I).mp e
  apply ext_of_iSup_eq_top U
  · exact top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem x⟩
  intro x
  let f := X.frobenius p zero
  have le : (U x).val ≤ f ⁻¹ᵁ (U x).val := (Scheme.frobenius_preimage zero _).ge
  rw [ideal_comap_of_le I f (U x) (U x) le, ideal_pow, Pi.pow_apply, eq, Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_pow]
  have z : f.appLE _ _ le (a x) = a x ^ p := by
    rw [Scheme.frobenius_appLE_apply]
    simp
  rw [z]

@[expose] def TrivialConormal (I : X.IdealSheafData) : Prop :=
  ∃ e : I.IsEffectiveCartier, pullback I.subschemeι (mk e.toInvertibleSheaf) = 1

theorem TrivialConormal.comap (t : TrivialConormal I) {Y : Scheme.{u}} (f : Y ⟶ X)
    (c : (I.comap f).IsEffectiveCartier) : TrivialConormal (I.comap f) := by
  obtain ⟨e, z⟩ := t
  refine ⟨c, ?_⟩
  rw [← e.pullback_mk_toInvertibleSheaf c, pullback_comp,
    ← subschemeMap_subschemeι _ _ _ (I.le_map_comap f), ← pullback_comp, z, pullback_one]

theorem TrivialConormal.frobenius (t : TrivialConormal I) (zero : (p : Γ(X, ⊤)) = 0) :
    TrivialConormal (I ^ p) := by
  have e : I.IsEffectiveCartier := t.choose
  rw [← frobenius_cartier e zero]
  exact t.comap _ (by rw [frobenius_cartier e zero]; exact TauCeti.isEffectiveCartier_pow e p)

theorem TrivialConormal.iterate (t : TrivialConormal I) (zero : (p : Γ(X, ⊤)) = 0) (r : ℕ) :
    TrivialConormal (I ^ p ^ r) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ p, pow_mul]
    exact ih.frobenius zero

theorem TrivialConormal.layer (t : TrivialConormal I) (a : ℕ) :
    ∃ (i : I.pushforwardSubscheme ⟶ (I ^ (a + 1)).pushforwardSubscheme)
      (g : (I ^ (a + 1)).pushforwardSubscheme ⟶ (I ^ a).pushforwardSubscheme),
      Mono i ∧ i ≫ g = 0 ∧ (I ^ (a + 1)).toPushforwardSubscheme ≫ g =
        (I ^ a).toPushforwardSubscheme := by
  obtain ⟨e, triv⟩ := t
  let d := TauCeti.isEffectiveCartier_pow e a
  have tr : mk ((InvertibleSheaf.pullback I.subschemeι).obj d.toInvertibleSheaf) = 1 := by
    rw [← pullback_mk, mk_toInvertibleSheaf_pow e a, pullback_pow, triv, one_pow]
  obtain ⟨b⟩ := LinearSystem.quotient_iso I d.toInvertibleSheaf tr
  rw [d.toInvertibleSheaf_obj] at b
  obtain ⟨i, g, z, ex, eq⟩ := cartier_layer d e
  have : Mono i := ex.mono_f
  rw [pow_succ]
  exact ⟨b.inv ≫ i, g, inferInstance, by rw [Category.assoc, z, Limits.comp_zero], eq⟩

end Surfaces.Eff
