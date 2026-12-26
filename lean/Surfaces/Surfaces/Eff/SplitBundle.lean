/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TensorUnit
public import Surfaces.Eff.FiniteTrace
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels

/-! # Splitting a representable cohomology dual on coherent modules -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red Surfaces.Eff.FiniteDuality

namespace Surfaces.Eff.QuotientTrace

universe u


open CategoryTheory.Limits

variable {X : Scheme.{u}} {P W : X.Modules}

theorem bundle_retract [P.IsQuasicoherent] [W.IsQuasicoherent]
    (h : isFiniteLocallyFree X P) (i : W ⟶ P) (r : P ⟶ W) (e : i ≫ r = 𝟙 W) :
    isFiniteLocallyFree X W := by
  apply (isFiniteLocallyFree_iff_forall_isAffineOpen W).mpr
  intro U aff
  obtain ⟨fin, proj⟩ := (isFiniteLocallyFree_iff_forall_isAffineOpen P).mp h U aff
  let a : Γ(W, U) →ₗ[Γ(X, U)] Γ(P, U) := ((sectionsFunctor U).map i).hom
  let b : Γ(P, U) →ₗ[Γ(X, U)] Γ(W, U) := ((sectionsFunctor U).map r).hom
  have eq : b.comp a = LinearMap.id := by
    have t := congrArg (sectionsFunctor U).map e
    rw [Functor.map_comp, (sectionsFunctor U).map_id] at t
    exact congrArg (fun g ↦ ModuleCat.Hom.hom g) t
  exact ⟨Module.Finite.of_surjective b (fun x ↦ ⟨a x, LinearMap.congr_fun eq x⟩),
    Module.Projective.of_split a b eq⟩

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] {n : ℕ}

/-- A trace together with a natural choice of representatives of functionals. -/
structure Lifts (t : Cohomology P n →ₗ[k] k) where
  lift : ∀ (M : X.Modules) [M.IsFinitePresentation], Module.Dual k (Cohomology M n) → (M ⟶ P)
  section_eq : ∀ (M : X.Modules) [M.IsFinitePresentation] (l : Module.Dual k (Cohomology M n)),
    t.comp (cohomologyMapBaseLinear k X (lift M l) n) = l
  natural : ∀ {M N : X.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation]
    (a : M ⟶ N) (l : Module.Dual k (Cohomology N n)),
    lift M (l.comp (cohomologyMapBaseLinear k X a n)) = a ≫ lift N l

/-- The fixed part of the endomorphism representing the trace represents the dual functor. -/
theorem Lifts.represents [P.IsFinitePresentation] (h : isFiniteLocallyFree X P)
    {t : Cohomology P n →ₗ[k] k} (s : Lifts t) :
    ∃ W : FiniteLocallyFreeSheaf X, DualizingAt k X n W.obj := by
  let e := s.lift P t
  have fixed (M : X.Modules) [M.IsFinitePresentation] (l : Module.Dual k (Cohomology M n)) :
      s.lift M l ≫ (e - 𝟙 P) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero]
    exact (s.natural (s.lift M l) t).symm.trans (congrArg (s.lift M) (s.section_eq M l))
  let d := e - 𝟙 P
  let i := kernel.ι d
  let r := kernel.lift d e (fixed P t)
  have ie : i ≫ e = i := by
    have w : i ≫ (e - 𝟙 P) = 0 := kernel.condition d
    rwa [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at w
  have ir : i ≫ r = 𝟙 _ := by
    rw [← cancel_mono i, Category.assoc, Category.id_comp]
    exact (congrArg (i ≫ ·) (kernel.lift_ι d e (fixed P t))).trans ie
  refine ⟨⟨kernel d, bundle_retract h i r ir⟩,
    t.comp (cohomologyMapBaseLinear k X i n), fun M fin ↦ ?_⟩
  have test (a : M ⟶ kernel d) :
      s.lift M ((t.comp (cohomologyMapBaseLinear k X i n)).comp
        (cohomologyMapBaseLinear k X a n)) = a ≫ i := by
    rw [LinearMap.comp_assoc, ← cohomologyMapBaseLinear_comp, s.natural, Category.assoc]
    exact congrArg (a ≫ ·) ie
  constructor
  · intro a b eq
    exact (cancel_mono i).mp ((test a).symm.trans ((congrArg (s.lift M) eq).trans (test b)))
  · intro l
    refine ⟨kernel.lift d _ (fixed M l), ?_⟩
    change (t.comp (cohomologyMapBaseLinear k X (kernel.ι d) n)).comp
      (cohomologyMapBaseLinear k X (kernel.lift d _ (fixed M l)) n) = l
    rw [LinearMap.comp_assoc, ← cohomologyMapBaseLinear_comp, kernel.lift_ι, s.section_eq]

end Surfaces.Eff.QuotientTrace
