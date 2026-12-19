/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Affine.OddPowers

/-! # Odd powers on the stalks of the geometric normalization -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Surfaces.Red.Frobenius

namespace Surfaces.Red.Kummer

universe u

open AlgebraicGeometry.Scheme.IdealSheafData

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [ExpChar k p]

set_option backward.isDefEq.respectTransparency.types false in
omit [ExpChar k p] in
private theorem normalized_stalks [Algebra k K] (h : RegularSurface k X)
    (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k)))
    {Z : Scheme.{u}} [IsIntegral Z] [IsRegular Z]
    (r : pullback (X ↘ Spec (.of k)) (Spec.algebraMap k K) ⟶ Z)
    [IsAffineHom r] [Surjective r]
    (charts : ∀ {U : Z.Opens}, IsAffineOpen U → OddPowers (r.app U).hom) :
    IsDominant (N.π ≫ r) ∧ ∀ x, OddPowers ((N.π ≫ r).stalkMap x).hom := by
  have := h.proper
  let f := X ↘ Spec (.of k)
  let g := Spec.algebraMap k K
  let I := vanishingIdeal (⊤ : TopologicalSpace.Closeds (pullback f g : Scheme))
  have : Surjective I.subschemeι := by
    constructor
    rw [← Set.range_eq_univ, I.range_subschemeι, coe_support_vanishingIdeal]
    rfl
  obtain ⟨hi, e, eq⟩ := N.presentation
  let ν := (I.subscheme.fromSpecStalk (genericPoint I.subscheme)).fromNormalization
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (I.subschemeι ≫ pullback.snd f g)
  let l := I.subschemeι ≫ r
  have : IsIntegral (I.subscheme.fromSpecStalk (genericPoint I.subscheme)).normalization :=
    inferInstance
  rw [eq]
  refine ⟨by infer_instance, fun x ↦ ?_⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((e.hom ≫ ν ≫ l) x)) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have : Nonempty (l ⁻¹ᵁ U) := ⟨⟨ν (e.hom x), hx⟩⟩
  have : Nonempty (ν ⁻¹ᵁ l ⁻¹ᵁ U) := ⟨⟨e.hom x, hx⟩⟩
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hU
  have ht : OddPowers (l.app U).hom :=
    (charts hU).surj _ (I.subschemeι.app_surjective _ (hU.preimage r))
  have inj : Function.Injective (l.app U).hom := by
    rw [Scheme.Hom.app_eq_appLE]
    exact l.appLE_injective_of_isDominant U _ le_rfl
  have ht' := odd_chart ν (hU.preimage l) (l.app U).hom inj ht
  apply odd_stalk _ x hx (hU.preimage _)
  exact ht'.surj _ (e.hom.app_surjective _ ((hU.preimage l).preimage ν))

omit [X.Over (Spec (.of k))] in
private theorem tower_square (f : X ⟶ Spec (.of k)) (L : Type u) [Field L]
    [Algebra k K] [Algebra k L] [Algebra L K] [IsScalarTower k L K] :
    ∃ r : pullback f (Spec.algebraMap k K) ⟶ pullback f (Spec.algebraMap k L),
      IsPullback r (pullback.snd f (Spec.algebraMap k K))
        (pullback.snd f (Spec.algebraMap k L)) (Spec.algebraMap L K) := by
  let g := Spec.algebraMap k K
  let a := Spec.algebraMap k L
  let b := Spec.algebraMap L K
  have comp : b ≫ a = g := by
    unfold b a g Spec.algebraMap
    rw [← Spec.map_comp, IsScalarTower.algebraMap_eq k L K]
    rfl
  have comm : pullback.fst f g ≫ f = (pullback.snd f g ≫ b) ≫ a := by
    rw [pullback.condition, Category.assoc, comp]
  let r := pullback.lift _ _ comm
  refine ⟨r, IsPullback.of_right ?_ (pullback.lift_snd _ _ comm)
    (IsPullback.of_hasPullback f a)⟩
  rw [show r ≫ pullback.fst f a = _ from pullback.lift_fst _ _ comm, comp]
  exact IsPullback.of_hasPullback f g

set_option backward.isDefEq.respectTransparency.types false in
/-- Factor through the separable part. All local rings there are factorial, and
each element of a stalk on the normalization has an odd power in the base stalk. -/
theorem geometric_stalks [Algebra k K] [Algebra.IsAlgebraic k K] (hp : Odd p)
    (h : RegularSurface k X)
    (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k))) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z)
      (_ : ∀ z : Z, UniqueFactorizationMonoid (Z.presheaf.stalk z))
      (q : N.Y ⟶ Z), IsDominant q ∧ ∀ x, OddPowers (q.stalkMap x).hom := by
  let L := separableClosure k K
  let f := X ↘ Spec (.of k)
  let a := Spec.algebraMap k L
  let b := Spec.algebraMap L K
  let g := Spec.algebraMap k K
  have := h.regularScheme
  have := h.proper
  have := regular_separable f L
  have : IrreducibleSpace (pullback f a : Scheme) :=
    pullback_of_geometrically h.irreducible.geometrically_irreducibleSpace L a
  have : IsIntegral (pullback f a : Scheme) :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  have du := (topologicalKrullDim_pullback_Spec_map_of_field (L := L) f).trans h.dimension
  obtain ⟨r, sq⟩ := tower_square (K := K) f L
  have : Surjective b := ⟨fun x ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have : IsAffineHom r := MorphismProperty.of_isPullback sq.flip (inferInstanceAs (IsAffineHom b))
  have : Surjective r := MorphismProperty.of_isPullback sq.flip (inferInstanceAs (Surjective b))
  refine ⟨pullback f a, inferInstance, fun z ↦ IsRegular.uniqueFactorizationMonoid_stalk z ?_,
    N.π ≫ r, normalized_stalks h N r ?_⟩
  · have hz := TauCeti.coheight_le_topologicalKrullDim z
    rw [du] at hz
    exact WithBot.coe_le_coe.mp hz
  · intro U hU
    let : (pullback f a : Scheme).Over (Spec (.of L)) := ⟨pullback.snd f a⟩
    let : (pullback f g : Scheme).Over (Spec (.of K)) := ⟨pullback.snd f g⟩
    have := expChar_of_injective_algebraMap (algebraMap k L).injective p
    rw [Scheme.Hom.app_eq_appLE]
    exact odd_pushout (k := L) (K := K) hp _ _ _
      (isPushout_baseRingToStructurePresheaf_app_of_flat (R := L) (R' := K) sq
        hU.isCompact hU.isQuasiSeparated rfl)

end Surfaces.Red.Kummer
