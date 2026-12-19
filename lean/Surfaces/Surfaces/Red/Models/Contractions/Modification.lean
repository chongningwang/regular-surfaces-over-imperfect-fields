/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.Blowdown
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

/-! # The function fields of a modification over the ground field -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Modification

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

theorem bijective (f : X ⟶ Y) [IsModification f] :
    Function.Bijective f.functionFieldMap.hom := by
  obtain ⟨U, hU, hV, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := f)
  have : Nonempty U := hU.nonempty.to_subtype
  have : Nonempty (f ⁻¹ᵁ U) := hV.nonempty.to_subtype
  have := Opens.isDominant_ι hU
  have := Opens.isDominant_ι hV
  let j := (f ⁻¹ᵁ U).ι
  have eq : f.functionFieldMap ≫ j.functionFieldMap =
      U.ι.functionFieldMap ≫ (f ∣_ U).functionFieldMap := by
    rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]
    simp only [morphismRestrict_ι, j]
  refine ⟨f.functionFieldMap.hom.injective, fun z ↦ ?_⟩
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
    (U.ι.functionFieldMap ≫ (f ∣_ U).functionFieldMap)).2 (j.functionFieldMap.hom z)
  rw [← eq] at ha
  exact ⟨a, j.functionFieldMap.hom.injective ha⟩

noncomputable def equiv (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] (f : X ⟶ Y) [IsModification f] [f.IsOver (Spec (.of k))] :
    X.functionField ≃ₐ[k] Y.functionField :=
  (AlgEquiv.ofBijective (f.functionFieldAlgHom k) (by
    refine ⟨(f.functionFieldAlgHom k).injective, fun z ↦ ?_⟩
    obtain ⟨y, eq⟩ := (bijective f).2 z
    exact ⟨y, (f.functionFieldAlgHom_apply k y).trans eq⟩)).symm

end Surfaces.Red.Modification
