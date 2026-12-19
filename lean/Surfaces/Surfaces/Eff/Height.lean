/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Root
public import Surfaces.Eff.RationalCurves

/-! # Exceptional fibers under a purely inseparable cover

Instead of normalizing a resolution in a bigger function field, resolve the
rational lift from the regular covering surface. The geometric exceptional
fibers of the point blowups are rational. Universal injectivity transfers
constancy to the original exceptional fibers.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k K : Type u} [Field k] [Field K] {T S Y W Z R P : Scheme.{u}}

/-- A proper map to a modification is onto if it covers the original space. -/
theorem onto_modification (q : W ⟶ S) [UniversallyClosed q] (μ : S ⟶ Y)
    [IsModification μ] [Surjective (q ≫ μ)] : Surjective q := by
  obtain ⟨U, _, dense, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := μ)
  refine ⟨dense.induction (P := fun x ↦ ∃ w, q w = x) ?_ q.isClosedMap.isClosed_range⟩
  intro x hx
  obtain ⟨w, hw⟩ := (q ≫ μ).surjective (μ x)
  change μ (q w) = μ x at hw
  have hw' : q w ∈ μ ⁻¹ᵁ U := show μ (q w) ∈ U from hw.symm ▸ (show μ x ∈ U from hx)
  have e : (μ ∣_ U) ⟨q w, hw'⟩ = (μ ∣_ U) ⟨x, hx⟩ := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe μ U ⟨q w, hw'⟩).trans
      (hw.trans (morphismRestrict_base_coe μ U ⟨x, hx⟩).symm)
  exact ⟨w, congrArg Subtype.val ((μ ∣_ U).homeomorph.injective e)⟩

/-- Classical elimination of indeterminacy on regular surfaces by point blowups.
Here the rational map to resolve is the inverse of a modification after a
dominant map. We specify the geometric description of each blowup only along
the chosen scalar extension. -/
@[expose] def Elimination (K : Type u) [Field K] [IsAlgClosed K] : Prop :=
  ∀ {l : Type u} [Field l] {T S Y : Scheme.{u}} [T.Over (Spec (.of l))]
    [IsIntegral S] [IsIntegral Y] (β : Y ⟶ Spec (.of l)) [IsProper β]
    (d : T ⟶ Y) [IsDominant d] (μ : S ⟶ Y) [IsModification μ],
    ProjectiveSurface l T → d ≫ β = T ↘ Spec (.of l) →
    ∃ (W : Scheme.{u}) (r : W ⟶ T) (_ : IsModification r) (q : W ⟶ S),
      q ≫ μ = r ≫ d ∧
      ∀ {T' : Scheme.{u}} (t : T' ⟶ T) (τ : T' ⟶ Spec (.of K))
        (j : Spec (.of K) ⟶ Spec (.of l)),
        IsPullback t τ (T ↘ Spec (.of l)) j → PointTower τ (pullback.snd r t)

/-- The property of a modification used in both the ruling argument and
the Euler characteristic argument. -/
@[expose] def ContractsRationally (β : Y ⟶ Spec (.of K)) (μ : S ⟶ Y) : Prop :=
  ∀ {P : Scheme.{u}} (π : P ⟶ Spec (.of K)), NoRationalCurves π →
    ∀ a : S ⟶ P, a ≫ π = μ ≫ β → Function.FactorsThrough a μ

theorem ContractsRationally.descend [IsIntegral S] [IsIntegral Y] [IsNormalScheme Y]
    {β : Y ⟶ Spec (.of K)} {μ : S ⟶ Y} [IsModification μ] (h : ContractsRationally β μ)
    {π : P ⟶ Spec (.of K)} (no : NoRationalCurves π) (a : S ⟶ P)
    (ha : a ≫ π = μ ≫ β) :
    ∃ b : Y ⟶ P, b ≫ π = β ∧ μ ≫ b = a := by
  obtain ⟨b, hb, -⟩ := Modification.descend μ a (h π no a ha)
  have := Modification.contraction μ
  exact ⟨b, (cancel_epi μ).mp (by rw [← Category.assoc, hb, ha]), hb⟩

theorem through_cover {d : T ⟶ Y} (inj : Function.Injective d) (μ : S ⟶ Y)
    (β : Y ⟶ Spec (.of K)) {q : W ⟶ S} [Surjective q] {r : W ⟶ T}
    (comm : q ≫ μ = r ≫ d) (tower : PointTower (d ≫ β) r) : ContractsRationally β μ := by
  intro P π no a ha
  obtain ⟨b, -, hb⟩ := tower.descend no (q ≫ a) (by
    rw [Category.assoc, ha, ← Category.assoc, comm, Category.assoc])
  intro x y eq
  obtain ⟨w, rfl⟩ := q.surjective x
  obtain ⟨z, rfl⟩ := q.surjective y
  change (q ≫ μ) w = (q ≫ μ) z at eq
  rw [comm] at eq
  change (q ≫ a) w = (q ≫ a) z
  rw [← hb]
  exact congrArg b (inj eq)

/-- Form the comparison map on the pulled-back resolutions. Surjectivity is
stable under base change even for nonreduced geometric fibers. -/
theorem compare_resolutions {d : T ⟶ Y} {μ : S ⟶ Y} {r : W ⟶ T}
    {q : W ⟶ S} [Surjective q] (comm : q ≫ μ = r ≫ d)
    {y : Z ⟶ Y} {s : R ⟶ S} {m : R ⟶ Z} (sq : IsPullback s m μ y) :
    ∃ Q : pullback r (pullback.fst d y) ⟶ R, Surjective Q ∧
      Q ≫ m = pullback.snd r (pullback.fst d y) ≫ pullback.snd d y := by
  have t := IsPullback.of_hasPullback d y
  have a := IsPullback.of_hasPullback r (pullback.fst d y)
  have b := a.paste_vert t
  rw [← comm] at b
  have c := b.of_bot' sq
  exact ⟨_, MorphismProperty.of_isPullback c inferInstance, sq.lift_snd _ _ _⟩

/-- The consequence of the height lemma needed for maps to an abelian variety
or a curve of positive genus. The covering morphism may have arbitrary height. -/
theorem height_exceptional [IsAlgClosed K] (elim : Elimination K)
    [T.Over (Spec (.of k))] (h : ProjectiveSurface k T)
    [IsIntegral S] [IsIntegral Y] {β : Y ⟶ Spec (.of k)} [IsProper β]
    (d : T ⟶ Y) [IsUniversalHomeomorphism d] (hd : d ≫ β = T ↘ Spec (.of k))
    {μ : S ⟶ Y} [IsModification μ] {y : Z ⟶ Y} {s : R ⟶ S} {m : R ⟶ Z}
    {δ : Z ⟶ Spec (.of K)} {j : Spec (.of K) ⟶ Spec (.of k)}
    (base : IsPullback y δ β j) (sq : IsPullback s m μ y) : ContractsRationally δ m := by
  obtain ⟨W, r, modif, q, comm, tower⟩ := elim β d μ h hd
  have : IsProper (q ≫ μ) := by
    rw [comm]
    have := h.proper
    have : IsProper (d ≫ β) := hd.symm ▸ h.proper
    have := IsProper.of_comp d β
    infer_instance
  have := IsProper.of_comp q μ
  have : Surjective (q ≫ μ) := by rw [comm]; infer_instance
  have := onto_modification q μ
  obtain ⟨Q, surj, e⟩ := compare_resolutions comm sq
  have t := (IsPullback.of_hasPullback d y).paste_vert base
  rw [hd] at t
  intro P π
  exact through_cover (IsUniversalHomeomorphism.isHomeomorph (pullback.snd d y)).injective
    m δ e (tower _ _ _ t) π

end Surfaces.Eff
