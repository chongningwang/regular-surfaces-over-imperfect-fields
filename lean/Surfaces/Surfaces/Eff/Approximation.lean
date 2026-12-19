/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Geometric
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-! # Descending a geometric modification to a Frobenius twist

The limit theorem is stated for arbitrary modifications, with a finite set
of coefficients. We prove that these coefficients lie in the image of a
finite separable field followed by a single common root extension. This also
works when the full root field has infinite degree.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Cofinality of roots of finite separable extensions in the algebraic closure. -/
theorem finite_separable_powers (k : Type u) [Field k] [Algebra k K]
    [Algebra.IsAlgebraic k K] (p : ℕ) [ExpChar k p] (s : Finset K) :
    ∃ (L : IntermediateField k K) (_ : FiniteDimensional k L) (_ : Algebra.IsSeparable k L)
      (n : ℕ), ∀ x ∈ s, x ^ p ^ n ∈ L := by
  have := expChar_of_injective_ringHom (algebraMap k (separableClosure k K)).injective p
  choose d hd using fun x : K ↦ IsPurelyInseparable.pow_mem (separableClosure k K) p x
  let n := s.sup d
  let E := (fun x : K ↦ x ^ p ^ n) '' (s : Set K)
  let L := IntermediateField.adjoin k E
  have : Finite E := (s.finite_toSet.image _).to_subtype
  have le : L ≤ separableClosure k K := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := hd x
    have eq : x ^ p ^ d x ∈ separableClosure k K := ha ▸ a.property
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show d x ≤ n from Finset.le_sup hx)
    change x ^ p ^ n ∈ separableClosure k K
    rw [hb, pow_add, pow_mul]
    exact pow_mem eq _
  exact ⟨L, inferInstanceAs (FiniteDimensional k ↥(IntermediateField.adjoin k E)),
    Algebra.IsSeparable.of_algHom k (separableClosure k K) (IntermediateField.inclusion le),
    n, fun x hx ↦ IntermediateField.subset_adjoin k E ⟨x, hx, rfl⟩⟩

theorem root_embedding (k : Type u) [Field k] [Algebra k K] [Algebra.IsAlgebraic k K]
    [IsAlgClosed K] (p : ℕ) [CharP k p] [Fact p.Prime] (s : Finset K) :
    ∃ (L : IntermediateField k K) (_ : FiniteDimensional k L) (_ : Algebra.IsSeparable k L)
      (_ : CharP L p) (n : ℕ) (j : Spec (.of K) ⟶ Spec (.of L)),
        (j ≫ (Spec (.of L)).iterateFrobenius p (characteristic L p) n) ≫
            Spec.algebraMap k L = Spec.algebraMap k K ∧
          ∀ x ∈ s, x ∈ (Spec.preimage j).hom.range := by
  have := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨L, fin, sep, n, hs⟩ := finite_separable_powers k p s
  have hl := charP_of_injective_algebraMap (algebraMap k L).injective p
  let e := iterateFrobeniusEquiv K p n
  let r := e.symm.toRingHom.comp (algebraMap L K)
  let j := Spec.map (CommRingCat.ofHom r)
  have eq : j ≫ (Spec (.of L)).iterateFrobenius p (characteristic L p) n =
      Spec.algebraMap L K := by
    rw [← Scheme.Spec_map_iterateFrobenius]
    unfold j
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change e.symm (algebraMap L K (x ^ p ^ n)) = algebraMap L K x
    rw [map_pow]
    exact e.symm_apply_apply _
  refine ⟨L, fin, sep, hl, n, j, ?_, ?_⟩
  · rw [eq, Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦
      (IsScalarTower.algebraMap_apply k L K x).symm))
  · intro x hx
    unfold j
    rw [Spec.preimage_map]
    exact ⟨⟨_, hs x hx⟩, e.symm_apply_apply x⟩

variable (k K)

/-- Noetherian approximation for a proper birational morphism. All sufficiently
large fields of definition, including infinite ones, are allowed. -/
@[expose] def SpreadModification : Prop :=
  ∀ {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))] {R : Scheme.{u}} [IsIntegral R]
    (m : R ⟶ Extend k K X) [IsModification m], ∃ s : Finset K,
    ∀ (l : Type u) [Field l] (u : Spec (.of l) ⟶ Spec (.of k))
      (j : Spec (.of K) ⟶ Spec (.of l)), j ≫ u = Spec.algebraMap k K →
      (∀ x ∈ s, x ∈ (Spec.preimage j).hom.range) →
      ∀ {Y : Scheme.{u}} (a : Y ⟶ X) (β : Y ⟶ Spec (.of l)),
        IsPullback a β (X ↘ Spec (.of k)) u →
        ∃ (S : Scheme.{u}) (_ : IsIntegral S) (μ : S ⟶ Y) (_ : IsModification μ)
          (y : Extend k K X ⟶ Y) (v : R ⟶ S), y ≫ a = Extend.fst k K X ∧
          IsPullback y (Extend.base k K X) β j ∧ IsPullback v m μ y

variable {k K}

theorem exceptional_positive [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    (spread : SpreadModification k K) (elim : Elimination K) (p : ℕ)
    [Fact p.Prime] [CharP k p] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : RegularSurface k X) (n : GeomNormal k X)
    {R : Scheme.{u}} [IsIntegral R] (m : R ⟶ Extend k K X) [IsModification m] :
    ContractsRationally (Extend.base k K X) m := by
  have := h.proper
  have := n.integral h
  obtain ⟨s, hs⟩ := spread m
  obtain ⟨L, fin, sep, char, b, j, eq, coeff⟩ := root_embedding k p s
  let _ := Extend.over k L X
  let f := Extend.base k L X
  let F := (Spec (.of L)).iterateFrobenius p (characteristic L p) b
  have sq := (IsPullback.of_hasPullback f F).paste_horiz (Extend.square k L X)
  rw [Category.assoc] at eq
  obtain ⟨S, int, μ, modif, y, v, -, base, pull⟩ := hs L _ j eq coeff _ _ sq
  have : IsIntegral (pullback f F : Scheme) :=
    (n.integral h).geometrically_isIntegral _ _ _ sq
  have := Extend.proper L h
  have : IsProper (pullback.snd f F) := by unfold f; infer_instance
  have r := Extend.etale L h
  let d := f.iterateRelativeFrobenius p (characteristic L p) b
  intro P π
  exact height_exceptional elim (projective r) d (f.iterateRelativeFrobenius_snd _ _ _)
    base pull π

/-- Over a perfect field there is no need to descend the modification. -/
theorem exceptional_regular [IsAlgClosed K] (elim : Elimination K)
    {Y R : Scheme.{u}} [Y.Over (Spec (.of K))] (h : RegularSurface K Y)
    [IsIntegral R] (m : R ⟶ Y) [IsModification m] :
    ContractsRationally (Y ↘ Spec (.of K)) m := by
  have := h.integral
  have := h.proper
  have a : IsPullback (𝟙 Y) (Y ↘ Spec (.of K)) (Y ↘ Spec (.of K)) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have b : IsPullback (𝟙 R) m m (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
  intro P π
  exact height_exceptional elim (projective h) (𝟙 _) (Category.id_comp _) a b π

end Surfaces.Eff
