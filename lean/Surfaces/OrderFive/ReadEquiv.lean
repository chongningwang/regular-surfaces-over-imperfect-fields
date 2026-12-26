/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.Boundary

/-! # Recovering regular functions from their torus values -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

open Surfaces.Eff.ProductTrace TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory
set_option backward.isDefEq.respectTransparency false

private local instance : S.Over (Spec (.of ell)) := ⟨sToBase⟩

theorem read_inj : Function.Injective readMap := by
  have aux {X : Scheme} (f : X ⟶ S) [IsOpenImmersion f]
      (V : S.Opens) (e : V = f.opensRange) (h : ⊤ ≤ f ⁻¹ᵁ V) :
      Function.Injective (f.appLE V ⊤ h) := by
    have eq : V = f ''ᵁ ⊤ := e.trans f.image_top_eq_opensRange.symm
    clear e
    subst V
    rw [← f.appIso_hom']
    exact (ConcreteCategory.bijective_of_isIso _).injective
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).hom).injective.comp
    (aux torusMap center center_eq _)

def readEquiv : Γ(S, center) ≃+* B :=
  RingEquiv.ofBijective readMap.hom ⟨read_inj, read_surjective⟩

theorem lift_pair (i j : Fin 4) (V : S.Opens) (hv : V = U i ⊓ U j)
    (inc : center ≤ V) (x : B) (hx : (x.val : K) ∈ pair i j) :
    ∃ a : Γ(S, V), readEquiv (S.presheaf.map (homOfLE inc).op a) = x := by
  have he := hv.trans (range_overlap i j).symm
  have h : ⊤ ≤ overlapMap i j ⁻¹ᵁ V := fun p _ ↦ he.ge ⟨p, rfl⟩
  have h' := (top_le center_eq.ge).trans (torusMap.preimage_mono inc)
  have e := factor (overlapMap i j) torusMap _ (torus_factor i j) V h h'
  let y : ↥(R i ⊔ R j) := ⟨x.val, (le_of_eq (pair_eq i j).symm) hx⟩
  obtain ⟨a, ha⟩ := read_onto (overlapMap i j) V he h
    ((Scheme.ΓSpecIso (.of ↥(R i ⊔ R j))).inv y)
  refine ⟨a, ?_⟩
  change readMap _ = _
  unfold readMap
  rw [← ConcreteCategory.comp_apply, ← Category.assoc, Scheme.Hom.map_appLE, e,
    ConcreteCategory.comp_apply, ha, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

theorem read_scalar (c : ell) :
    readEquiv (S.presheaf.map center.leTop.op (baseRingToGlobalSections ell S c)) =
      algebraMap ell B c := by
  have e : torusMap ≫ sToBase = Spec.map (CommRingCat.ofHom (algebraMap ell B)) := by
    rw [torusMap, sToBase, Category.assoc, PrincipalAtlas.chartInclusion_toBase,
      PrincipalAtlas.chartToBase, Red61.AffineGluing.specMap, ← Spec.map_comp]
    rfl
  change readMap (S.presheaf.map center.leTop.op
    (sToBase.appTop ((Scheme.ΓSpecIso (.of ell)).inv c))) = _
  unfold readMap
  rw [← ConcreteCategory.comp_apply, ← Category.assoc, Scheme.Hom.map_appLE]
  change (torusMap.appTop ≫ _) (sToBase.appTop _) = _
  rw [← ConcreteCategory.comp_apply, ← Category.assoc, ← Scheme.Hom.comp_appTop, e,
    Scheme.ΓSpecIso_naturality, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

end
end Surfaces.Eff.OrderFive.Residue
