/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Etale.Point
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Étale vanishing on affine integral proper schemes over an algebraically closed field -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

namespace Surfaces.Red.Kummer

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {S : Scheme.{u}}

/-- Global functions give a finite integral extension of the base, hence the
structure morphism of a proper integral affine scheme is an isomorphism. -/
private theorem iso_base [IsAffine S] [IsIntegral S] (f : S ⟶ Spec (.of k))
    [IsProper f] : IsIso f := by
  let e := Scheme.ΓSpecIso (.of k)
  let g := e.inv ≫ f.appTop
  have hint : g.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2 (e := e.symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective _).mpr
    (IsAlgClosed.ringHom_bijective_of_isIntegral g.hom hint)
  have : IsIso f.appTop := by
    rw [show f.appTop = e.hom ≫ g by simp [g]]
    infer_instance
  rw [show f = S.isoSpec.hom ≫ Spec.map f.appTop ≫ (Spec (.of k)).isoSpec.inv by
    rw [← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]]
  infer_instance

private theorem localSite_of_iso (f : S ⟶ Spec (.of k)) [IsIso f] :
    (smallEtaleTopology S).IsLocalSite where
  eq_top_of_mem R hR := by
    let j := asIso f
    let i : Etale.mk (𝟙 S) ≅ Etale.mk (inv f) :=
      MorphismProperty.Over.isoMk j (IsIso.hom_inv_id f)
    let e := terminalIsoIsTerminal (Etale.mkIdTerminal S) ≪≫ i
    rw [← Sieve.id_mem_iff_eq_top, ← e.hom_inv_id]
    exact R.downward_closed (mem_of_mem_smallEtaleTopology (inv f) hR e.inv) _

local instance (X : Scheme.{u}) :
    HasExt.{u + 2} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) := HasExt.standard _

/-- The affine case of proper finiteness in every positive degree. -/
theorem smallH_affine [IsAffine S] [IsIntegral S] (f : S ⟶ Spec (.of k)) [IsProper f]
    (F : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u + 1}) (n : ℕ) :
    Subsingleton (Sheaf.H.{u + 2} F (n + 1)) := by
  have := iso_base f
  have := localSite_of_iso f
  have : Projective ((constantSheaf (smallEtaleTopology S) AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift ℤ))) :=
    (constantSheafΓAdj _ _).map_projective _ inferInstance
  exact Abelian.Ext.subsingleton_of_projective _ F n

theorem finite_H2_affine [IsAffine S] [IsIntegral S] (f : S ⟶ Spec (.of k)) [IsProper f] :
    Finite (H2 S) := by
  have := smallH_affine f ((restrictEtale S).obj (kernel (square S))) 1
  exact Finite.of_injective _ (smallSiteEquiv S (kernel (square S)) 2).injective

end Surfaces.Red.Kummer
