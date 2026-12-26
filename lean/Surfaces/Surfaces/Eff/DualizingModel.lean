/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RationalDuality
public import Surfaces.Eff.DualizingModification
public import Surfaces.Eff.ChartFreeness
public import Surfaces.Eff.ResolutionEvaluation

/-! # Comparing the two dualizing sheaves on a principalizing model -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

open CanonicalExistence

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]

/-- The dualizing sheaf of the modified surface pushes forward to the
dualizing sheaf whose affine ideals were principalized. -/
theorem rational_dualizing_model (amp : HasAmpleLine Y) (dim : topologicalKrullDim Y = 2)
    (rat : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z)
      (g : Z ⟶ Y) (_ : IsModification g),
      letI : Z.Over (Spec (.of k)) := ⟨g ≫ Y ↘ Spec (.of k)⟩
      ∃ (N : Z.Modules) (_ : N.IsFinitePresentation) (_ : DualizingAt k Z 2 N),
      HasAmpleLine Z ∧ topologicalKrullDim Z = 2 ∧
      (∀ V : Z.Opens, IsAffineOpen V → RationalModifications V.toScheme) ∧
      (∃ W : Index.{u} → Z.Opens, iSup W = ⊤ ∧ ∀ i,
        ∃ (h : IsAffineOpen (W i)) (J : Ideal Γ(Z, W i)), J ≠ ⊥ ∧
          Nonempty (N.restrict h.fromSpec ≅ tilde (ModuleCat.of Γ(Z, W i) J))) ∧
      ∃ (M : Y.Modules) (_ : M.IsFinitePresentation) (_ : DualizingAt k Y 2 M),
        (∃ a : (pullback g).obj M ⟶ N,
          IsIso ((pullbackPushforwardAdjunction g).homEquiv M N a) ∧
          IsIso ((restrictFunctor (g ⁻¹ᵁ g.isoLocus).ι).map a)) ∧
        ∃ U : Index.{u} → Y.Opens, iSup U = ⊤ ∧ ∀ i,
          ∃ (h : IsAffineOpen (U i)) (I : Ideal Γ(Y, U i)), I ≠ ⊥ ∧
            Nonempty (M.restrict h.fromSpec ≅ tilde (ModuleCat.of Γ(Y, U i) I)) ∧
            ((chartIdeal h I).comap g).IsEffectiveCartier := by
  obtain ⟨M, fp, dual, Z, int, norm, g, modif, a, rz, charts⟩ :=
    principal_dualizing_model (k := k) amp dim rat
  let : Z.Over (Spec (.of k)) := ⟨g ≫ Y ↘ Spec (.of k)⟩
  have : g.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsProper (Z ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (g ≫ Y ↘ Spec (.of k)))
  have dz := ((IsModification.birational g).topologicalKrullDim_eq_of_locallyOfFiniteType
    (Z ↘ Spec (.of k)) (Y ↘ Spec (.of k))).trans dim
  obtain ⟨N, fn, can, upstairs⟩ := ideal_atlas (k := k) a dz
  obtain ⟨e⟩ := rational_dualizing_iso g a dim rat dual can
  let adj := pullbackPushforwardAdjunction g
  refine ⟨Z, int, norm, g, modif, N, fn, can, a, dz, rz, upstairs, M, fp,
    dual, ⟨(adj.homEquiv M N).symm e.hom, ?_, ?_⟩, charts⟩
  · rw [Equiv.apply_symm_apply]
    infer_instance
  rw [Adjunction.homEquiv_counit, Functor.map_comp]
  have := ResolutionApproximation.counit g N
  infer_instance

end Surfaces.Eff
