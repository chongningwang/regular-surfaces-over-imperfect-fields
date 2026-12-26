/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PointBlowup
public import Surfaces.Eff.Height

/-! # Elimination on the original surface suffices for geometric descent -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Eff

universe u

/-- A sequence of actual blowups of reduced closed points, before changing the field.
Each center is regular of local dimension two. -/
inductive BlowupTower {T : Scheme.{u}} : {X : Scheme.{u}} → (X ⟶ T) → Prop
  | id : BlowupTower (𝟙 T)
  | step {Y : Scheme.{u}} [IsIntegral Y] [IsNormalScheme Y] {r : Y ⟶ T}
      (rest : BlowupTower r) (y : Y) (cl : IsClosed {y})
      [IsRegularLocalRing (Y.presheaf.stalk y)] (dim : ringKrullDim (Y.presheaf.stalk y) = 2) :
      BlowupTower ((Y.fromSpecResidueField y).ker.blowupToBase ≫ r)

variable {k K : Type u} [Field k] [Field K] {T X Z W : Scheme.{u}}

theorem BlowupTower.modification [IsNoetherian T] {r : X ⟶ T} (h : BlowupTower r) :
    IsModification r := by
  induction h with
  | id => infer_instance
  | @step Y _ _ r rest y cl _ dim ih =>
    have := isNoetherian_of_finiteType r
    have := PointBlowup.modification y cl dim
    infer_instance

theorem PointTower.of_iso (τ : Z ⟶ Spec (.of K)) (g : W ⟶ Z) [IsIso g] : PointTower τ g := by
  have h : RationalFibers (𝟙 Z ≫ τ) g :=
    ⟨inferInstance, inferInstance, fun _ ↦
      .inl (Set.subsingleton_singleton.preimage g.homeomorph.injective)⟩
  simpa only [Category.comp_id] using PointTower.step g PointTower.id h

/-- Form the intermediate pullback at each step. The new surfaces need not be normal. -/
theorem BlowupTower.geometric [IsAlgClosed K] {β : T ⟶ Spec (.of k)} [IsProper β]
    {r : X ⟶ T} (h : BlowupTower r) {t : Z ⟶ T} {τ : Z ⟶ Spec (.of K)}
    {j : Spec (.of K) ⟶ Spec (.of k)} (base : IsPullback t τ β j)
    {a : W ⟶ X} {g : W ⟶ Z} (sq : IsPullback a g r t) : PointTower τ g := by
  have := isNoetherian_of_finiteType β
  induction h generalizing W with
  | id =>
    have := sq.isIso_snd_of_isIso
    exact PointTower.of_iso τ g
  | @step Y _ _ r rest y cl _ dim ih =>
    have := rest.modification
    have := isNoetherian_of_finiteType r
    have s := IsPullback.of_hasPullback r t
    have w := sq.of_bot' s
    have step := PointBlowup.rational y cl dim (s.paste_vert base) w
    have tower := PointTower.step _ (ih s) step
    rwa [s.lift_snd] at tower

/-- Resolve the rational lift by point blowups over the source field. -/
@[expose] def PointElimination : Prop :=
  ∀ {l : Type u} [Field l] {T S Y : Scheme.{u}} [T.Over (Spec (.of l))]
    [IsIntegral S] [IsIntegral Y] (β : Y ⟶ Spec (.of l)) [IsProper β]
    (d : T ⟶ Y) [IsDominant d] (μ : S ⟶ Y) [IsModification μ],
    ProjectiveSurface l T → d ≫ β = T ↘ Spec (.of l) →
    ∃ (W : Scheme.{u}) (r : W ⟶ T) (q : W ⟶ S), q ≫ μ = r ≫ d ∧ BlowupTower r

/-- The old geometric input follows for every algebraically closed extension field. -/
theorem PointElimination.geometric (h : PointElimination.{u}) (K : Type u) [Field K]
    [IsAlgClosed K] : Elimination K := by
  intro l _ T S Y _ _ _ β _ d _ μ _ proj hd
  obtain ⟨W, r, q, e, tower⟩ := h β d μ proj hd
  have := proj.proper
  have := isNoetherian_of_finiteType (T ↘ Spec (.of l))
  exact ⟨W, r, tower.modification, q, e, fun t _ _ base ↦
    tower.geometric base (IsPullback.of_hasPullback r t)⟩

end Surfaces.Eff
