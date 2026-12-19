/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteGround
public import Surfaces.Eff.Modification

/-! # Simultaneous descent of a finite family of ideals

We enlarge the intermediate field one ideal at a time. Closed immersions
descend by faithful flatness, and the earlier ideals pull back to every
larger stage.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

namespace FieldLimit

variable {X Y : Scheme.{u}} {K : Type u} [Field K]

theorem proper {F : Type u} [Field F] [Algebra F K]
    {x : X ⟶ Spec (.of K)} {y : Y ⟶ Spec (.of F)} {g : X ⟶ Y}
    (sq : IsPullback g x y (Spec.algebraMap F K)) [IsProper x] : IsProper y :=
  MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    sq.flip ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance

theorem ideal {W : Scheme.{u}} (I : X.IdealSheafData) {μ : W ⟶ Y} {g : X ⟶ Y}
    [Flat g] [Surjective g] [QuasiCompact g] {v : I.subscheme ⟶ W}
    (sq : IsPullback v I.subschemeι μ g) : μ.ker.comap g = I := by
  have : IsClosedImmersion μ := MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance
  rw [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback μ sq.flip, I.ker_subschemeι]

theorem ideals (p : ℕ) [Fact p.Prime] [CharP K p] (x : X ⟶ Spec (.of K)) [IsProper x]
    (t : Finset X.IdealSheafData) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra F K) (_ : Algebra.EssFiniteType ℤ F)
      (Y : Scheme.{u}) (g : X ⟶ Y) (y : Y ⟶ Spec (.of F)),
      IsPullback g x y (Spec.algebraMap F K) ∧
      ∀ I ∈ t, ∃ J : Y.IdealSheafData, J.comap g = I := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    let k := (⊥ : Subfield K)
    have : Algebra.EssFiniteType ℤ k := prime_finite p
    obtain ⟨s, Z, g, z, sq⟩ := model (↥k) x
    exact ⟨stage k K s, inferInstance, inferInstance, stage_finite s,
      Z, g, z, sq, by simp⟩
  | @insert I t _ ih =>
    obtain ⟨F, _, _, _, Y, g, y, sq, prev⟩ := ih
    have := proper sq
    have := isNoetherian_of_finiteType x
    obtain ⟨s, S, Z, v, a, μ, z, b, ab, -, q, r⟩ := exists_stage y sq I.subschemeι
    have : Flat a := MorphismProperty.of_isPullback q.flip inferInstance
    have : Surjective a := MorphismProperty.of_isPullback q.flip inferInstance
    have : QuasiCompact a := MorphismProperty.of_isPullback q.flip inferInstance
    refine ⟨stage F K s, inferInstance, inferInstance, stage_finite s, Z, a, z, q, ?_⟩
    intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hH
    · exact ⟨μ.ker, ideal H r⟩
    obtain ⟨J, e⟩ := prev H hH
    exact ⟨J.comap b, by rw [← Scheme.IdealSheafData.comap_comp, ab, e]⟩

end FieldLimit

end Surfaces.Eff
