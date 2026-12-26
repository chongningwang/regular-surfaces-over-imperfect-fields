/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteDefect
public import TauCeti.AlgebraicGeometry.Birational.KrullDimension

/-! # Selecting a projective model and assembling a regular modification -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} (b : HeightCover k X p)

noncomputable def HeightCover.defect {Z : Scheme.{u}} (π : Z ⟶ b.Y) : ℕ :=
  Module.finrank b.F Γ((π.higherDirectImage 1).obj (unit Z), ⊤)

theorem HeightCover.maximal_model [Fact p.Prime] [CharP k p] (r : RegularSurface k X) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z) (π : Z ⟶ b.Y),
      IsModification π ∧ HasAmpleLine Z ∧
      ∀ {W : Scheme.{u}} [IsIntegral W] [IsNormalScheme W] (g : W ⟶ b.Y)
        [IsModification g], HasAmpleLine W → b.defect g ≤ b.defect π := by
  classical
  obtain ⟨N, bound⟩ := b.global_bound r
  let P : ℕ → Prop := fun n ↦ ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z)
    (π : Z ⟶ b.Y), IsModification π ∧ HasAmpleLine Z ∧ b.defect π = n
  have init : P (b.defect (𝟙 b.Y)) :=
    ⟨b.Y, inferInstance, inferInstance, 𝟙 _, inferInstance, b.ample r, rfl⟩
  have le : b.defect (𝟙 b.Y) ≤ N := (bound (𝟙 b.Y)).2
  obtain ⟨Z, i, n, π, m, a, eq⟩ := Nat.findGreatest_spec le init
  refine ⟨Z, i, n, π, m, a, ?_⟩
  intro W _ _ g _ amp
  rw [eq]
  exact Nat.le_findGreatest (show b.defect g ≤ N from (bound g).2)
    (show P (b.defect g) from ⟨W, inferInstance, inferInstance, g, inferInstance, amp, rfl⟩)

theorem HeightCover.resolve_of_regular (r : RegularSurface k X)
    {Z : Scheme.{u}} [IsIntegral Z] (π : Z ⟶ b.Y) [IsModification π]
    (amp : HasAmpleLine Z) (reg : ∀ z : Z, IsRegularLocalRing (Z.presheaf.stalk z)) :
    Nonempty (Desingularization (b.Y ↘ Spec (.of b.F))) := by
  let : Z.Over (Spec (.of b.F)) := ⟨π ≫ b.Y ↘ Spec (.of b.F)⟩
  have : IsProper (Z ↘ Spec (.of b.F)) :=
    inferInstanceAs (IsProper (π ≫ b.Y ↘ Spec (.of b.F)))
  have := Modification.contraction π
  refine ⟨⟨Z, inferInstance, ⟨inferInstance, ?_, reg, inferInstance, amp, ?_⟩, π,
    inferInstance, rfl⟩⟩
  · exact ((IsModification.birational π).topologicalKrullDim_eq_of_locallyOfFiniteType
      (Z ↘ Spec (.of b.F)) (b.Y ↘ Spec (.of b.F))).trans (b.dimension r)
  · have eq : ⇑(baseRingToGlobalSections b.F Z) =
        ⇑π.appTop ∘ ⇑(baseRingToGlobalSections b.F b.Y) := by
      ext x
      rw [Function.comp_apply, baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
        show Z ↘ Spec (.of b.F) = π ≫ b.Y ↘ Spec (.of b.F) from rfl,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [eq]
    exact (ConcreteCategory.bijective_of_isIso (π.app ⊤)).comp b.constants

end Surfaces.Eff
