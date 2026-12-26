/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.SectionKunneth
public import Surfaces.Eff.Frames
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! # Independence of pulled-back sections over an affine chart -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory
open scoped TensorProduct

namespace Surfaces.Eff.ProductTrace

universe u

variable {X Y Z S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S} {p : Z ⟶ X} {q : Z ⟶ Y}
  {I : Type u} [Fintype I]

theorem independent_chart (H : IsPullback p q f g) [QuasiCompact f]
    [QuasiSeparated f] [Flat g] (M : X.Modules) [M.IsQuasicoherent] {W : S.Opens}
    (hW : IsAffineOpen W) {U : Y.Opens} (hu : IsAffineOpen U) (h : U ≤ g ⁻¹ᵁ W)
    (b : Module.Basis I Γ(S, W) Γ((pushforward f).obj M, W)) (r : I → Γ(Y, U))
    (zero : ∑ i, q.app U (r i) • p.pullbackSectionsLE M (f ⁻¹ᵁ W) (q ⁻¹ᵁ U)
      ((Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq H.w h).le.trans inf_le_left)
      (b i) = 0) : ∀ i, r i = 0 := by
  have hUY := Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq H.w h
  let N := (pushforward f).obj M
  let : Algebra Γ(S, W) Γ(Y, U) := (g.appLE W U h).hom.toAlgebra
  let : Module Γ(S, W) Γ(M, f ⁻¹ᵁ W) := (inferInstance : Module Γ(S, W) Γ(N, W))
  let : Algebra Γ(S, W) Γ(X, f ⁻¹ᵁ W) := (f.appLE W (f ⁻¹ᵁ W) le_rfl).hom.toAlgebra
  have : IsScalarTower Γ(S, W) Γ(X, f ⁻¹ᵁ W) Γ(M, f ⁻¹ᵁ W) := .of_algebraMap_smul fun r m ↦ by
    rw [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE_eq_app]
    rfl
  let : Module Γ(Y, U) Γ((pullback p).obj M, q ⁻¹ᵁ U) :=
    (inferInstance : Module Γ(Y, U) Γ((pushforward q).obj ((pullback p).obj M), U))
  let : Algebra Γ(Y, U) Γ(Z, q ⁻¹ᵁ U) := (q.appLE U (q ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  have : IsScalarTower Γ(Y, U) Γ(Z, q ⁻¹ᵁ U) Γ((pullback p).obj M, q ⁻¹ᵁ U) :=
    .of_algebraMap_smul fun r m ↦ by
      rw [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE_eq_app]
      rfl
  let : Module Γ(S, W) Γ((pullback p).obj M, q ⁻¹ᵁ U) :=
    Module.compHom _ (algebraMap Γ(S, W) Γ(Y, U))
  have : IsScalarTower Γ(S, W) Γ(Y, U) Γ((pullback p).obj M, q ⁻¹ᵁ U) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hβ := Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear_of_isQuasiSeparated p M H
    hW hu h (UX := f ⁻¹ᵁ W) le_rfl (f.isCompact_preimage hW.isCompact)
    (f.isQuasiSeparated_preimage hW.isQuasiSeparated) hUY
  let b' : Module.Basis I Γ(S, W) Γ(M, f ⁻¹ᵁ W) := b
  apply Fintype.linearIndependent_iff.mp (IsBaseChange.basis b' hβ).linearIndependent r
  simp only [IsBaseChange.basis_apply, Scheme.Hom.pullbackSectionsLEBaseLinear_apply]
  exact zero


variable {k : Type u} [Field k] [X.Over (Spec (.of k))] {a : X ⟶ Spec (.of k)}
    {d : Y ⟶ Spec (.of k)}

theorem independent_pull (H : IsPullback p q a d) [IsProper a]
    (ha : X ↘ Spec (.of k) = a) (M : X.Modules) [M.IsQuasicoherent]
    (b : Module.Basis I k Γ(M, ⊤)) {U : Y.Opens} (hu : IsAffineOpen U)
    (r : I → Γ(Y, U))
    (zero : ∑ i, q.app U (r i) • p.pullbackSectionsLE M ⊤ (q ⁻¹ᵁ U) le_top (b i) = 0) :
    ∀ i, r i = 0 := by
  let : Module Γ(Spec (.of k), ⊤) Γ(M, ⊤) :=
    (inferInstance : Module Γ(Spec (.of k), ⊤) Γ((pushforward a).obj M, ⊤))
  let e : k ≃+* Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have he : ∀ (c : k) (x : Γ(M, ⊤)), e c • x = c • x := by
    intro c x
    rw [base_smul_globalSections, baseRingToGlobalSections_apply, ha]
    rfl
  let b' : Module.Basis I Γ(Spec (.of k), ⊤) Γ((pushforward a).obj M, ⊤) := b.mapCoeffs e he
  apply independent_chart H M (isAffineOpen_top _) hu le_top b' r
  have eq (i : I) : b' i = b i := b.mapCoeffs_apply e he i
  simp only [eq]
  exact zero

end Surfaces.Eff.ProductTrace
