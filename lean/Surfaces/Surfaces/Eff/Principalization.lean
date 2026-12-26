/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PrincipalStage
public import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-! # Principalization by one finite tower of point blowups -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

universe u

variable {T : Scheme.{u}} [IsNoetherian T]

/-- Descend first in the uniform colength bound, then in the number of
points still exceeding the next bound. The induction retains the composite
tower from the original base, including any earlier blowups. -/
theorem Stage.finish (I : T.IdealSheafData) {n : ℕ}
    {Y : Scheme.{u}} [IsIntegral Y] [IsNormalScheme Y] {r : Y ⟶ T}
    (tower : BlowupTower r) (s : Stage (I.comap r) n) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z) (q : Z ⟶ T),
      BlowupTower q ∧ ∀ z, ((I.comap q).stalkIdeal z).IsPrincipal := by
  induction n generalizing Y with
  | zero =>
    refine ⟨Y, inferInstance, inferInstance, r, tower, fun y ↦ ?_⟩
    by_contra bad
    exact bad (s.bound y bad).zero
  | succ n lower =>
    generalize count : (pending (I.comap r) n).ncard = m
    induction m using Nat.strong_induction_on generalizing Y with
    | ind m fewer =>
      by_cases active : (pending (I.comap r) n).Nonempty
      · obtain ⟨y, hy⟩ := active
        have := tower.modification
        have := isNoetherian_of_finiteType r
        have cl := s.closed y hy.1
        have := s.regular y hy.1
        have dim := s.dim y hy.1
        let K := (Y.fromSpecResidueField y).ker
        have := normal_blowup y cl dim
        have := PointBlowup.modification y cl dim
        have := (IsModification.birational K.blowupToBase).irreducibleSpace
        have := isIntegral_of_irreducibleSpace_of_isReduced K.blowup
        have step := s.advance hy
        have t := BlowupTower.step tower y cl dim
        refine fewer (pending (I.comap (K.blowupToBase ≫ r)) n).ncard ?_ t ?_ rfl
        · rw [Scheme.IdealSheafData.comap_comp, ← count]
          exact step.2
        rw [Scheme.IdealSheafData.comap_comp]
        exact step.1
      exact lower tower (s.lower active)

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

private theorem principal_off (dim : ringKrullDim R = 2) (p : PrimeSpectrum R)
    (ne : p ≠ closedPoint R) :
    IsPrincipalIdealRing ((Spec (.of R)).presheaf.stalk p) := by
  have := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two dim.le
  have np : p.asIdeal ≠ maximalIdeal R := fun h ↦ ne (PrimeSpectrum.ext h)
  obtain ⟨x, hx⟩ := (TauCeti.IsRegularLocalRing.isPrincipal_of_ne_maximalIdeal dim.le np).principal
  have height : p.asIdeal.height ≤ 1 := by
    rw [hx]
    apply Ideal.height_span_singleton_le_one
    exact fun h ↦ p.isPrime.ne_top (hx.trans (Ideal.span_singleton_eq_top.mpr h))
  have := IsLocalization.AtPrime.isPrincipalIdealRing_of_height_le_one height
    (Localization.AtPrime p.asIdeal)
  let e := (Spec.stalkIso (.of R) p).commRingCatIsoToRingEquiv
  exact IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective

theorem initial_stage (dim : ringKrullDim R = 2) (I : (Spec (.of R)).IdealSheafData) :
    ∃ n, Stage I n := by
  let y : Spec (.of R) := closedPoint R
  have sub : badSet I ⊆ {y} := by
    intro p hp
    by_contra ne
    exact hp ((principal_off dim p ne).principal _)
  let e := (stalkClosedPointIso (.of R)).commRingCatIsoToRingEquiv
  have reg : IsRegularLocalRing ((Spec (.of R)).presheaf.stalk y) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  have d : ringKrullDim ((Spec (.of R)).presheaf.stalk y) = 2 := e.ringKrullDim.trans dim
  have ex : ∃ n, Bound (I.stalkIdeal y) n := by
    by_cases h : I.stalkIdeal y = ⊥
    · exact ⟨0, 0, ⊤, by simp [h], by simp⟩
    exact bounded d.le _ h
  obtain ⟨n, hn⟩ := ex
  refine ⟨n, (Set.finite_singleton y).subset sub, ?_, ?_, ?_, ?_⟩
  all_goals
    intro p hp
    have eq : p = y := sub hp
    subst p
  · exact isClosed_singleton_closedPoint R
  · exact reg
  · exact d
  · exact hn

/-- Every ideal sheaf on the spectrum of a regular local surface becomes
stalkwise principal on one finite tower of regular closed point blowups. -/
theorem principalize (dim : ringKrullDim R = 2) (I : (Spec (.of R)).IdealSheafData) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z) (q : Z ⟶ Spec (.of R)),
      BlowupTower q ∧ ∀ z, ((I.comap q).stalkIdeal z).IsPrincipal := by
  have := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two dim.le
  obtain ⟨n, hn⟩ := initial_stage dim I
  exact Stage.finish I BlowupTower.id (n := n) (by rw [Scheme.IdealSheafData.comap_id]; exact hn)

end Surfaces.Eff.QuadraticTransform
