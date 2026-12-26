/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RationalCurves
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Fibers of proper contractions after extension of the ground field -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Eff.PointBlowup

universe u

variable {k K : Type u} [Field k] [Field K] {X Y Z W : Scheme.{u}}

/-- Flat base change preserves the contraction, even if the new target is nonnormal. -/
theorem contraction {f : X ⟶ Y} [IsContraction f] {t : Z ⟶ Y} [Flat t]
    {a : W ⟶ X} {g : W ⟶ Z} (sq : IsPullback a g f t) : IsContraction g := by
  have : IsContraction (pullback.snd f t) :=
    ⟨isIso_app_pullback_snd_of_flat f t (fun _ ↦ inferInstance)⟩
  rw [← sq.isoPullback_hom_snd]
  infer_instance

theorem singleton_of_finite (f : X ⟶ Y) [IsContraction f] (y : Y)
    (fin : (f ⁻¹' {y}).Finite) : (f ⁻¹' {y}).Subsingleton := by
  obtain ⟨V, hy, h⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f y fin
  have := (isContraction_iff_isIso (f ∣_ V)).mp inferInstance
  rintro x (hx : f x = y) z (hz : f z = y)
  have a : x ∈ f ⁻¹ᵁ V := show f x ∈ V from hx.symm ▸ hy
  have b : z ∈ f ⁻¹ᵁ V := show f z ∈ V from hz.symm ▸ hy
  have eq : (f ∣_ V) ⟨x, a⟩ = (f ∣_ V) ⟨z, b⟩ := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe f V ⟨x, a⟩).trans
      ((hx.trans hz.symm).trans (morphismRestrict_base_coe f V ⟨z, b⟩).symm)
  exact congrArg Subtype.val ((f ∣_ V).homeomorph.injective eq)

/-- A closed center stays a set of closed points. Its base change can have nilpotents. -/
theorem closed_above {β : Y ⟶ Spec (.of k)} [LocallyOfFiniteType β]
    {t : Z ⟶ Y} {τ : Z ⟶ Spec (.of K)} {j : Spec (.of K) ⟶ Spec (.of k)}
    (base : IsPullback t τ β j) (z : Z) (cl : IsClosed {t z}) : IsClosed {z} := by
  let i := Y.fromSpecResidueField (t z)
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp cl
  have : IsFinite (i ≫ β) :=
    (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace (f := i ≫ β)).mpr inferInstance
  let b := pullback.snd i t
  have : IsFinite (b ≫ τ) :=
    MorphismProperty.of_isPullback ((IsPullback.of_hasPullback i t).paste_vert base)
      inferInstance
  have : DiscreteTopology (pullback i t : Scheme.{u}) := by
    have h := (b ≫ τ).isDiscrete_preimage (isDiscrete_univ_iff.mpr inferInstance)
    rwa [Set.preimage_univ, isDiscrete_univ_iff] at h
  have m : z ∈ Set.range b := by
    rw [show b = pullback.snd i t from rfl, Scheme.Pullback.range_snd]
    simp [i, Scheme.range_fromSpecResidueField]
  obtain ⟨w, hw⟩ := m
  have : IsClosedImmersion b := inferInstanceAs (IsClosedImmersion (pullback.snd i t))
  simpa only [Set.image_singleton, hw] using
    b.isClosedMap _ (isClosed_discrete ({w} : Set (pullback i t : Scheme.{u})))

/-- An infinite closed fiber embedded in the projective line fills it. -/
theorem line_of_infinite (f : X ⟶ Y) (τ : Y ⟶ Spec (.of K)) (y : Y)
    (p : Spec (.of K) ⟶ Y) (sec : p ≫ τ = 𝟙 _) (ran : Set.range p = {y})
    (inf : (f ⁻¹' {y}).Infinite) (e : pullback f p ⟶ projectiveLine K)
    [IsClosedImmersion e] (he : e ≫ projectiveLine K ↘ Spec (.of K) = pullback.snd f p) :
    ∃ i : (projectiveLine.toOver K).left ⟶ X,
      i ≫ f ≫ τ = (projectiveLine.toOver K).hom ∧ Set.range i = f ⁻¹' {y} := by
  have hr : Set.range (pullback.fst f p) = f ⁻¹' {y} := by
    rw [Scheme.Pullback.range_fst, ran]
  have := Scheme.IsCurveOver.isNoetherian K (projectiveLine K)
  have cl := e.isClosedMap.isClosed_range
  have mem : genericPoint (projectiveLine K) ∈ Set.range e := by
    by_contra h
    have fin := Scheme.finite_of_isClosed_of_genericPoint_notMem
      (projectiveLine.isCurveOver K).topologicalKrullDim_eq_one.le cl h
    have := (Set.finite_range_iff e.isClosedEmbedding.injective).mp fin
    rw [← hr] at inf
    exact inf (Set.finite_range _)
  have : Surjective e := ⟨fun x ↦ (genericPoint_specializes x).mem_closed cl mem⟩
  have := isIso_of_isClosedImmersion_of_surjective e
  refine ⟨inv e ≫ pullback.fst f p, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc (pullback.fst f p), pullback.condition,
      Category.assoc, sec, Category.comp_id, ← he, IsIso.inv_hom_id_assoc]
    rfl
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, (inv e).surjective.range_eq,
    Set.image_univ, hr]

/-- Pull a relative projective embedding back along any field-valued point. -/
theorem embed_fiber {R : Type u} [CommRing R] {f : X ⟶ Spec (.of R)}
    {p : Spec (.of K) ⟶ Spec (.of R)} {a : W ⟶ X} {b : W ⟶ Spec (.of K)}
    (sq : IsPullback a b f p) (e : X ⟶ projectiveLine R) [IsClosedImmersion e]
    (he : e ≫ projectiveLine R ↘ Spec (.of R) = f) :
    ∃ i : W ⟶ projectiveLine K, IsClosedImmersion i ∧ i ≫ projectiveLine K ↘ Spec (.of K) = b := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective p
  let _ : Algebra R K := φ.hom.toAlgebra
  have t : IsPullback (projectiveLine.baseChangeProjection R K)
      (projectiveLine K ↘ Spec (.of K)) (projectiveLine R ↘ Spec (.of R)) (Spec.map φ) :=
    projectiveLine.isPullback_baseChangeProjection R K
  rw [← he] at sq
  exact ⟨_, MorphismProperty.of_isPullback (sq.of_bot' t) inferInstance, t.lift_snd _ _ _⟩

end Surfaces.Eff.PointBlowup
