/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SurfaceProgram

/-! # Bounding contractions by detecting degree one on projective lines

Keep the ambient space of classes on the starting surface. After each contraction
restrict to a proper subspace containing the classes pulled back from the target.
Strict transforms of projective lines remain projective lines, so detection persists.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff
open RegularSurface

universe u v

variable {k : Type u} [Field k] {A B : Model k}

private theorem strict_line (s : Model.Step A B) (t : CodimensionOnePoint B.X)
    {K : Type u} [Field K] (e : projectiveLine K ≅ (prime t).subscheme) :
    ∃ d : projectiveLine K ≅ (prime (s.data.strict t)).subscheme,
      d.hom ≫ (prime (s.data.strict t)).subschemeι ≫ s.f =
        e.hom ≫ (prime t).subschemeι := by
  have im := s.data.image t
  generalize eq : Finsupp.single t (1 : ℤ) = D at im
  cases im with
  | contracted _ => exact (Finsupp.single_ne_zero.mpr one_ne_zero eq).elim
  | strict j g over modif comm =>
    obtain rfl := (Finsupp.single_left_inj one_ne_zero).mp eq
    let _ := curveOver k (s.data.strict t)
    let _ := curveOver k t
    have := B.regular.prime_curve t
    have := Modification.finite k g
    have : IsNormalScheme (projectiveLine K) := by
      constructor <;> intro x <;> infer_instance
    have := IsNormalScheme.of_isOpenImmersion e.inv
    have := IsModification.isIso_of_isFinite g
    refine ⟨e ≪≫ (asIso g).symm, ?_⟩
    simp [comm]

/-- A class of degree one on a projective line over its own constant field. -/
@[expose] def IsTwistOne {K : Type u} [Field K] (L : LineBundleClass (projectiveLine K)) : Prop :=
  ∃ M : InvertibleSheaf (projectiveLine K), L = LineBundleClass.mk M ∧
    Nonempty (M.obj ≅ Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) 1)

variable {V : Type v} [AddCommGroup V] [Module k V]

/-- For a fixed finite chain one may first choose a simultaneous trivializing
cover of just the line bundles occurring in the chain. -/
@[expose] def DetectsOn (A : Model k) (S : Finset (LineBundleClass A.X))
    (c : LineBundleClass A.X → V) : Prop :=
  ∀ (t : CodimensionOnePoint A.X) (K : Type u) [Field K]
    (e : projectiveLine K ≅ (prime t).subscheme) (L : LineBundleClass A.X), L ∈ S →
    IsTwistOne (pullback (e.hom ≫ (prime t).subschemeι) L) →
    ∃ W : Submodule k V, c L ∉ W ∧
      ∀ M ∈ S, pullback (e.hom ≫ (prime t).subschemeι) M = 1 → c M ∈ W

theorem finite_tests_of_not_short (n : ℕ) (bad : ¬ ShortChains n A) :
    ∃ S : Finset (LineBundleClass A.X), ∀ (V : Type v) [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (c : LineBundleClass A.X → V), DetectsOn A S c →
      ∀ U : Submodule k V, (∀ L ∈ S, c L ∈ U) → n ≤ Module.finrank k U := by
  classical
  induction n generalizing A with
  | zero => exact ⟨∅, fun _ _ _ _ _ _ _ _ ↦ Nat.zero_le _⟩
  | succ n ih =>
    rw [ShortChains] at bad
    obtain ⟨B, h⟩ := not_forall.mp bad
    obtain ⟨s, fail⟩ := not_forall.mp h
    obtain ⟨S, bound⟩ := ih fail
    let L := LineBundleClass.mk s.data.first.isEffectiveCartier.toInvertibleSheaf
    let T := insert L (S.image (pullback s.f))
    have mem (M) (hm : M ∈ S) : pullback s.f M ∈ T :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm)
    refine ⟨T, ?_⟩
    intro V _ _ _ c detect U inside
    have hl : L ∈ T := Finset.mem_insert_self _ _
    obtain ⟨K, _, e, twist⟩ := s.data.first.exists_iso
    obtain ⟨W, out, hw⟩ := detect _ K e L hl ⟨_, pullback_mk _ _, twist⟩
    have smaller : U ⊓ W < U :=
      lt_of_le_not_ge inf_le_left (fun hu ↦ out (hu (inside L hl)).2)
    apply Nat.succ_le_of_lt
    refine lt_of_le_of_lt (bound V (fun M ↦ c (pullback s.f M)) ?_ (U ⊓ W) ?_)
      (Submodule.finrank_lt_finrank_of_lt smaller)
    · intro t F _ j N hn one
      obtain ⟨d, eq⟩ := strict_line s t j
      have comp (M : LineBundleClass B.X) :
          pullback (d.hom ≫ (prime (s.data.strict t)).subschemeι) (pullback s.f M) =
            pullback (j.hom ≫ (prime t).subschemeι) M := by
        rw [pullback_comp, Category.assoc, eq]
      obtain ⟨P, hp, hP⟩ := detect _ F d _ (mem N hn) (by rw [comp]; exact one)
      exact ⟨P, hp, fun M hm hM ↦ hP _ (mem M hm) ((comp M).trans hM)⟩
    · intro M hm
      refine ⟨inside _ (mem M hm), hw _ (mem M hm) ?_⟩
      obtain ⟨Z, g, j, eq, t, ht⟩ := s.data.contracted
      rw [pullback_comp, Category.assoc, eq, ← pullback_comp, ← pullback_comp,
        eq_one_of_forall_specializes ht (pullback j M), pullback_one, pullback_one]

end Surfaces.Eff
