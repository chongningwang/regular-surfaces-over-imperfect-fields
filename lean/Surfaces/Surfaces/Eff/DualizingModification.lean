/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SurfaceDualizing
public import Surfaces.Eff.SimultaneousCartier
public import Surfaces.Eff.RationalPersistence
public import Surfaces.Eff.ChartFreeness

/-! # A projective normal modification principalizing the dualizing ideals -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red
namespace Surfaces.Eff

universe u

open CanonicalExistence

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]

/-- A single dualizing sheaf on the base and a single normal projective modification.
All three affine presentations of the sheaf acquire Cartier total transforms.
No invertibility of the dualizing sheaf upstairs is assumed. -/
theorem principal_dualizing_model (amp : HasAmpleLine Y) (dim : topologicalKrullDim Y = 2)
    (rat : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme) :
    ∃ (M : Y.Modules) (_ : M.IsFinitePresentation) (_ : DualizingAt k Y 2 M)
      (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z) (g : Z ⟶ Y),
      IsModification g ∧ HasAmpleLine Z ∧
      (∀ V : Z.Opens, IsAffineOpen V → RationalModifications V.toScheme) ∧
      ∃ U : Index.{u} → Y.Opens, iSup U = ⊤ ∧ ∀ i,
        ∃ (h : IsAffineOpen (U i)) (I : Ideal Γ(Y, U i)), I ≠ ⊥ ∧
          Nonempty (M.restrict h.fromSpec ≅ tilde (ModuleCat.of Γ(Y, U i) I)) ∧
          ((chartIdeal h I).comap g).IsEffectiveCartier := by
  classical
  obtain ⟨M, fp, tr, U, cover, charts⟩ := ideal_atlas (k := k) amp dim
  choose h I hI using charts
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  obtain ⟨Z, int, norm, g, modif, a, pr⟩ := simultaneous_cartier (Y ↘ Spec (.of k))
    (fun i ↦ chartIdeal (h i) (I i)) (fun i ↦ chartIdeal_ne_bot _ (hI i).1) Finset.univ
  let : Z.Over (Spec (.of k)) := ⟨g ≫ Y ↘ Spec (.of k)⟩
  have : IsProper (Z ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (g ≫ Y ↘ Spec (.of k)))
  exact ⟨M, fp, tr, Z, int, norm, g, modif, a,
    fun V aff ↦ rational_persistence (k := k) g dim amp a rat V aff, U, cover,
    fun i ↦ ⟨h i, I i, (hI i).1, (hI i).2, pr i (Finset.mem_univ _)⟩⟩

end Surfaces.Eff
