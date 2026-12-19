/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FieldLimit
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.Algebra.Algebra.ZMod

/-! # Finite Frobenius at every finite stage of field descent
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits Opposite

namespace FieldLimit

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem finite_frobenius (p : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra.EssFiniteType ℤ k] : (frobenius k p).Finite := by
  let F := (frobenius k p).fieldRange
  have : Algebra.EssFiniteType F k := .of_comp ℤ F k
  have : Algebra.IsAlgebraic F k := by
    refine ⟨fun x ↦ IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_⟩
    exact isAlgebraic_algebraMap (A := k) ((frobenius k p).rangeRestrictField x)
  exact (RingHom.finite_algebraMap.mpr
    (Algebra.finite_of_essFiniteType_of_isAlgebraic (F := F) (E := k))).comp
      (.of_surjective (frobenius k p).rangeRestrictField
        (frobenius k p).rangeRestrictFieldEquiv.surjective)

theorem stage_finite [Algebra.EssFiniteType ℤ k] (s : Finset K) :
    Algebra.EssFiniteType ℤ (stage k K s) := by
  exact .comp ℤ k _

theorem prime_finite (p : ℕ) [Fact p.Prime] [CharP K p] :
    Algebra.EssFiniteType ℤ (⊥ : Subfield K) := by
  let _ := _root_.ZMod.algebra K p
  have : Finite (⊥ : Subfield K) := Finite.of_equiv _ (Subfield.botEquivZMod K p).symm.toEquiv
  have : Module.Finite ℤ (⊥ : Subfield K) := Module.Finite.of_finite
  infer_instance

attribute [local instance] IsCofiltered.isConnected in
theorem model (k : Type u) [Field k] [Algebra k K]
    {X : Scheme.{u}} (x : X ⟶ Spec (.of K)) [LocallyOfFinitePresentation x]
    [QuasiCompact x] [QuasiSeparated x] :
    ∃ (s : Finset K) (Y : Scheme.{u}) (g : X ⟶ Y) (y : Y ⟶ Spec (.of (stage k K s))),
      IsPullback g x y (Spec.algebraMap (stage k K s) K) := by
  let c := (Over.forget _).mapCone (cone k K)
  have lim : IsLimit c := isLimitOfPreserves (Over.forget _) (limit k K)
  let o := op (∅ : Finset K)
  have : CompactSpace (c.pt : Scheme) := inferInstanceAs (CompactSpace (Spec (.of K)))
  have : CompactSpace ((spectra k K ⋙ Over.forget _).obj o) :=
    inferInstanceAs (CompactSpace (Spec (.of (stage k K o.unop))))
  have : QuasiSeparatedSpace ((spectra k K ⋙ Over.forget _).obj o) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec (.of (stage k K o.unop))))
  have aff {i j : (Finset K)ᵒᵖ} (h : i ⟶ j) :
      IsAffineHom ((spectra k K ⋙ Over.forget _).map h) :=
    inferInstanceAs (IsAffineHom (Spec.map ((diagram k K).map h.unop)))
  obtain ⟨i, S, y, _, _, _, v, t⟩ := lim.exists_isPullback_of_finitePresentation o x
  exact ⟨i.unop, S, v, y, t⟩

end FieldLimit

end Surfaces.Eff
