/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Frobenius.Charts

/-! # Height one for the normalization over any intermediate extension -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Frobenius

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [ExpChar k p]

theorem root_map (ht : HeightOne p (algebraMap k K)) :
    ∃ d : K →+* k, ∀ x, algebraMap k K (d x) = x ^ p := by
  choose r hr using ht
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have inj := (algebraMap k K).injective
  exact ⟨{ toFun := r
           map_zero' := inj (by rw [hr, zero_pow (expChar_pos k p).ne', map_zero])
           map_one' := inj (by rw [hr, one_pow, map_one])
           map_add' := fun a b ↦ inj (by rw [map_add, hr, hr, hr, add_pow_expChar])
           map_mul' := fun a b ↦ inj (by rw [map_mul, hr, hr, hr, mul_pow]) }, hr⟩

theorem height_pushout (ht : HeightOne p (algebraMap k K))
    {A B : CommRingCat.{u}} (a : CommRingCat.of k ⟶ A)
    (b : CommRingCat.of K ⟶ B) (i : A ⟶ B)
    (sq : IsPushout a (CommRingCat.ofHom (algebraMap k K)) i b) :
    HeightOne p i.hom := by
  intro z
  rcases subsingleton_or_nontrivial B with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Nontrivial A := i.hom.domain_nontrivial
  let _ : Algebra k A := a.hom.toAlgebra
  let _ : Algebra K B := b.hom.toAlgebra
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have := expChar_of_injective_algebraMap (algebraMap k A).injective p
  have := expChar_of_injective_algebraMap (algebraMap K B).injective p
  obtain ⟨d, hd⟩ := root_map ht
  let F := CommRingCat.ofHom (frobenius A p)
  let G := CommRingCat.ofHom (frobenius B p)
  let r := CommRingCat.ofHom d ≫ a
  have comm : a ≫ F = CommRingCat.ofHom (algebraMap k K) ≫ r := by
    ext x
    have e : d (algebraMap k K x) = x ^ p :=
      (algebraMap k K).injective (by rw [hd, map_pow])
    change a.hom x ^ p = a.hom (d (algebraMap k K x))
    rw [e, map_pow]
  have eq : sq.desc F r comm ≫ i = G := by
    apply sq.hom_ext
    · rw [sq.inl_desc_assoc]
      ext x
      exact map_pow i.hom x p
    · rw [sq.inr_desc_assoc, show r = _ from rfl, Category.assoc, sq.w]
      ext x
      change b.hom (algebraMap k K (d x)) = b.hom x ^ p
      rw [hd, map_pow]
  exact ⟨sq.desc F r comm z, congr($eq z)⟩

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

theorem normal_extension_height [IsIntegral X] [IsNormalScheme X] [IsProper (X ↘ Spec (.of k))]
    (ht : HeightOne p (algebraMap k K))
    (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k))) :
    let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
    IsDominant f ∧ ∀ x, HeightOne p (f.stalkMap x).hom := by
  apply normal_height_of_charts _ N (expChar_pos k p)
  intro U hU
  let g := Spec.algebraMap k K
  let f := X ↘ Spec (.of k)
  let _ : (pullback f g : Scheme).Over (Spec (.of K)) := ⟨pullback.snd f g⟩
  have sq : IsPullback (pullback.fst f g) (pullback f g ↘ Spec (.of K)) f
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := IsPullback.of_hasPullback f g
  rw [Scheme.Hom.app_eq_appLE]
  exact height_pushout ht _ _ _
    (isPushout_baseRingToStructurePresheaf_app_of_flat sq hU.isCompact hU.isQuasiSeparated rfl)

theorem extension_height (h : RegularSurface k X) (ht : HeightOne p (algebraMap k K))
    (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k))) :
    let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
    IsDominant f ∧ ∀ x, HeightOne p (f.stalkMap x).hom := by
  have := h.integral
  have := h.regularScheme
  have := h.proper
  exact normal_extension_height ht N

end Surfaces.Red.Frobenius
