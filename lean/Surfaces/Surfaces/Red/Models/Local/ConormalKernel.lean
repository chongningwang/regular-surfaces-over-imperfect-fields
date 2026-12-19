/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Local.ChartConstants

/-! # The kernel of restriction to the conormal bundle -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}}

open AlgebraicGeometry.Scheme.IdealSheafData

variable (I : X.IdealSheafData) {V : X.Opens}

/-- A section of a Cartier ideal with zero conormal restriction lies
locally in the square. Here the square is taken before taking sections. -/
theorem conormal_kernel (eff : I.IsEffectiveCartier) (sub : ⊤ ≤ I.subschemeι ⁻¹ᵁ V)
    (s : Γ(I.sheaf, V)) (zero : I.subschemeι.pullbackSectionsLE I.sheaf V ⊤ sub s = 0) :
    (show Γ(X, V) from I.sheafι.app V s) ∈ (I ^ 2).sections V := by
  have := eff.isInvertible_sheaf
  let g := I.subschemeι
  have vanish : g.pullbackSections I.sheaf V s = 0 := by
    have : IsIso (homOfLE sub) :=
      ⟨homOfLE le_top, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    apply (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullback g).obj I.sheaf).presheaf.map (homOfLE sub).op)).1
    rw [map_zero]
    rwa [Scheme.Hom.pullbackSectionsLE_apply] at zero
  rw [pow_two]
  apply mem_sections_of_forall_exists
  intro x hx
  obtain ⟨U, t, hu⟩ := exists_mem_trivialization I.sheaf x
  obtain ⟨W, aff, hw, le⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ U ⊓ V from ⟨hu, hx⟩)
  let j : W ⟶ U := homOfLE (le.trans inf_le_left)
  let l : W ⟶ V := homOfLE (le.trans inf_le_right)
  let e := I.sheaf.presheaf.map j.op (I.sheaf.trivializationGenerator t)
  have gen : W ≤ I.sheaf.nonvanishingLocus e := by
    unfold e
    rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl (le.trans inf_le_left)
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus gen (I.sheaf.presheaf.map l.op s)
  dsimp only at hr
  have h : r ∈ I.sections W := by
    rw [mem_sections_iff]
    apply injective_smul_of_le_nonvanishingLocus (Ample.generator g I.sheaf aff gen)
    change g.app W r • g.pullbackSections I.sheaf W e = (0 : Γ(I.subscheme, g ⁻¹ᵁ W)) • _
    rw [zero_smul, ← map_smulₛₗ, hr, ← Scheme.Hom.pullbackSections_restrict, vanish, map_zero]
  refine ⟨W, l, hw, ?_⟩
  have eq : X.presheaf.map l.op (I.sheafι.app V s) =
      r * (show Γ(X, W) from I.sheafι.app W e) := by
    rw [← I.sheafι_app_map, ← hr]
    exact (Hom.app_smul I.sheafι r e).trans (unit_smul_eq_mul X W r (I.sheafι.app W e))
  rw [eq]
  exact mul_mem_sections_mul h (I.sheafι_app_mem W e)

end Surfaces.Red.LinearSystem
