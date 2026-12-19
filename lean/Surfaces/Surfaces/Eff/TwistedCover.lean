/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TwistNonreduced
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Normal
public import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-! # The twisted-cover theorem in arbitrary dimension

The normalized cyclic extension has the required local generators on
affine trivializations. Miracle flatness applies since the cover is a
homeomorphism of regular schemes. The last conclusion uses the actual
normalization of the geometric base change.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

namespace Twist

theorem flat_of_regular {Y S : Scheme.{u}} [TauCeti.AlgebraicGeometry.IsRegular Y]
    [TauCeti.AlgebraicGeometry.IsRegular S] (f : Y ⟶ S) [IsFinite f]
    (homeo : IsHomeomorph f) : Flat f := by
  let e : Y ≃o S :=
    { Equiv.ofBijective f homeo.bijective with
      map_rel_iff' := by
        intro x y
        change f x ≤ f y ↔ x ≤ y
        rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
        exact homeo.isEmbedding.isInducing.specializes_iff }
  apply Flat.of_stalkMap
  intro y
  have := IsRegular.isRegularLocalRing_stalk y
  have := IsRegular.isRegularLocalRing_stalk (f y)
  apply f.flat_stalkMap_of_isCohenMacaulay_of_quasiFiniteAt (f.quasiFiniteAt y)
    TauCeti.IsRegularLocalRing.isCohenMacaulay
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight]
  exact congrArg _ (Order.coheight_orderIso e y).symm

variable {k : Type u} [Field k] {X S : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p] {L : LineBundleClass X}

/-- Triviality on the normalization of the integral geometric fiber. -/
@[expose] def GeometricTrivial (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L : LineBundleClass X) : Prop :=
  let T := Extend k (AlgebraicClosure k) X
  ∃ _ : IsIntegral T, pullback (T.fromSpecStalk (genericPoint T)).fromNormalization
    (pullback (Extend.fst k (AlgebraicClosure k) X) L) = 1

variable [S.Over (Spec (.of (RatFunc k)))] {g : S ⟶ X} [IsDominant g]
  (q : IsPullback g (S ↘ Spec (.of (RatFunc k))) (X ↘ Spec (.of k))
    (Spec.algebraMap k (RatFunc k)))

include q in
theorem geometric [IsIntegral X] [IsIntegral S] {d : Datum p L}
    (c : CyclicCover p (coefficient k d g)) (h : RegularVariety k X)
    (triv : GeometricTrivial k L) :
    let _ := c.over (RatFunc k)
    ¬ GeometricallyReduced (c.Y ↘ Spec (.of (RatFunc k))) := by
  have hp := (Fact.out : p.Prime).one_lt
  have := h.proper
  have := h.irreducible
  let F := AlgebraicClosure k
  let T := Extend k F X
  obtain ⟨int, line⟩ := triv
  have : GeometricallyReduced (X ↘ Spec (.of k)) :=
    (Frobenius.geometricallyReduced_iff (K := F) hp
      (fun _ ↦ IsAlgClosed.exists_pow_nat_eq _ (by omega)) _).mpr inferInstance
  have geom := GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible
    (X ↘ Spec (.of k))
  let j := T.fromSpecStalk (genericPoint T)
  let ν := j.fromNormalization
  have : IsProper (Extend.base k F X) :=
    MorphismProperty.of_isPullback (Extend.square k F X) inferInstance
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (Extend.base k F X)
  have : IsModification ν := inferInstance
  have := isNormalScheme_normalization_of_field (K := T.functionField) j
  have : Surjective (Extend.fst k F X) :=
    MorphismProperty.of_isPullback (Extend.square k F X).flip inferInstance
  let _ : j.normalization.Over (Spec (.of F)) := ⟨ν ≫ Extend.base k F X⟩
  have : IsProper (j.normalization ↘ Spec (.of F)) :=
    inferInstanceAs (IsProper (ν ≫ Extend.base k F X))
  refine nonreduced q c h geom ν rfl ?_ ((pullback_comp ..).symm.trans line)
  have : IsIso ν.functionFieldMap :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (Modification.bijective ν)
  rw [← ν.SpecMap_functionFieldMap_fromSpecStalk]
  infer_instance

include q in
/-- The cover exists for every choice of rational equation of the torsion line. -/
theorem twisted_cover (h : RegularVariety k X) (ord : orderOf L = p) :
    let _ := h.integral
    let _ := (variety q h).integral
    ∀ d : Datum p L, ∃ c : CyclicCover p (coefficient k d g),
      let _ := c.over (RatFunc k)
      Flat c.f ∧ RegularVariety (RatFunc k) c.Y ∧ pullback c.f (pullback g L) = 1 ∧
      (∀ (n : ℕ) (ω : InvertibleSheaf S), DualizingAt (RatFunc k) S n ω.obj →
        DualizingAt (RatFunc k) c.Y n ((InvertibleSheaf.pullback c.f).obj ω).obj) ∧
      (GeometricTrivial k L → ¬ GeometricallyReduced (c.Y ↘ Spec (.of (RatFunc k)))) := by
  intro _ _ d
  have ne : L ≠ 1 := fun e ↦ (Fact.out : p.Prime).ne_one
    (ord.symm.trans (orderOf_eq_one_iff.mpr e))
  obtain ⟨c⟩ := exists_cover h d ne q
  let _ := c.over (RatFunc k)
  have s := projective q c h ord
  have := s.regular
  have := (variety q h).regular
  exact ⟨c, flat_of_regular c.f (IsUniversalHomeomorphism.isHomeomorph c.f),
    s, trivial q c h, fun _ _ ↦ canonical q c h, geometric q c h⟩

end Twist

end Surfaces.Eff
