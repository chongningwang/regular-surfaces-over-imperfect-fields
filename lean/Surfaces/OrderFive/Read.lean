/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.Grid

/-! # Restriction of regular functions to the torus -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

open Surfaces.Eff.ProductTrace

set_option backward.isDefEq.respectTransparency false

theorem read_onto {X : Scheme} (f : X ⟶ S) [IsOpenImmersion f]
    (V : S.Opens) (e : V = f.opensRange) (h : ⊤ ≤ f ⁻¹ᵁ V) :
    Function.Surjective (f.appLE V ⊤ h) := by
  have eq : V = f ''ᵁ ⊤ := e.trans f.image_top_eq_opensRange.symm
  clear e
  subst V
  rw [← f.appIso_hom']
  exact (ConcreteCategory.bijective_of_isIso _).surjective

theorem top_le (f : torusMap.opensRange ≤ center) : ⊤ ≤ torusMap ⁻¹ᵁ center :=
  fun x _ ↦ f ⟨x, rfl⟩

def readMap : Γ(S, center) ⟶ CommRingCat.of B :=
  torusMap.appLE center ⊤ (top_le center_eq.ge) ≫ (Scheme.ΓSpecIso (.of B)).hom

theorem read_surjective : Function.Surjective readMap :=
  (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).hom).surjective.comp
    (read_onto torusMap center center_eq _)

theorem factor {X : Scheme.{0}} {A : Subalgebra ell L}
    (g : Spec (.of A) ⟶ X) (f : Spec (.of B) ⟶ X) (i : A ≤ B)
    (eq : Red61.AffineGluing.specMap i ≫ g = f) (V : X.Opens) (h : ⊤ ≤ g ⁻¹ᵁ V) (h' : ⊤ ≤ f ⁻¹ᵁ V) :
    f.appLE V ⊤ h' ≫ (Scheme.ΓSpecIso (.of B)).hom =
      g.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of A)).hom ≫
        CommRingCat.ofHom (Subalgebra.inclusion i).toRingHom := by
  subst f
  rw [← Scheme.ΓSpecIso_naturality, ← Category.assoc]
  change _ = (g.appLE V ⊤ h ≫ (Red61.AffineGluing.specMap i).app ⊤) ≫ _
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  rfl

theorem read_side (i j : Fin 4) (V : S.Opens) (hv : U i ⊓ U j ≤ V)
    (inc : center ≤ V) (x : Γ(S, V)) :
    ((readMap (S.presheaf.map (homOfLE inc).op x) : L) : K) ∈ pair i j := by
  have h : ⊤ ≤ overlapMap i j ⁻¹ᵁ V :=
    fun p _ ↦ hv ((range_overlap i j).le ⟨p, rfl⟩)
  have h' : ⊤ ≤ torusMap ⁻¹ᵁ V := (top_le center_eq.ge).trans (torusMap.preimage_mono inc)
  have e := factor (overlapMap i j) torusMap _ (torus_factor i j) V h h'
  let a : ↥(R i ⊔ R j) :=
    (Scheme.ΓSpecIso (.of ↥(R i ⊔ R j))).hom ((overlapMap i j).appLE V ⊤ h x)
  have eq : (readMap (S.presheaf.map (homOfLE inc).op x) : L) = (a : L) := by
    unfold readMap
    rw [← ConcreteCategory.comp_apply, ← Category.assoc, Scheme.Hom.map_appLE, e]
    rfl
  rw [eq]
  have ha : (a : L) ∈ R i ⊔ R j := a.property
  exact (le_of_eq (pair_eq i j)) ha

open CategoryTheory.MonoidalCategory Scheme.Modules

def functional : Γ((𝟙_ S.Modules), center) →+ ell :=
  edgeRes.comp (B.val.toRingHom.toAddMonoidHom.comp readMap.hom.toAddMonoidHom)

theorem nonzero : ∃ s, functional s ≠ 0 := by
  let b : B := ⟨witness, witness_mem⟩
  obtain ⟨x, hx⟩ := read_surjective b
  refine ⟨x, ?_⟩
  change edgeRes (readMap x : L) ≠ 0
  rw [hx]
  exact witness_res

theorem kill {i j : Fin 4} (side : Side i j) {V : S.Opens} (hv : U i ⊓ U j ≤ V)
    (inc : center ≤ V) (x : Γ((𝟙_ S.Modules), V)) :
    functional (ProductTrace.restrict (𝟙_ S.Modules) inc x) = 0 :=
  side _ (read_side i j V hv inc x)

end
end Surfaces.Eff.OrderFive.Residue
