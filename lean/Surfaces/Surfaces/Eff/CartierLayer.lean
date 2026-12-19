/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Pencil
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import all TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import all TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct

/-! # Successive layers of a Cartier divisor

For effective Cartier divisors A and B the restriction from A+B to A
has kernel O(−A) on B. We use the sequence both for lifting sections
and for counting functions on thickenings.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory Scheme.IdealSheafData

theorem cokernel_extension {C : Type*} [Category* C] [Abelian C] {R S T : ShortComplex C}
    (r : R.ShortExact) (s : S.ShortExact) (t : T.ShortExact)
    (a : R.X₁ ≅ S.X₁) (b : R.X₂ ≅ T.X₁) (c : T.X₂ ≅ S.X₂)
    (sq : R.f ≫ b.hom ≫ T.f ≫ c.hom = a.hom ≫ S.f) :
    ∃ (i : R.X₃ ⟶ S.X₃) (p : S.X₃ ⟶ T.X₃) (z : i ≫ p = 0),
      (ShortComplex.mk i p z).ShortExact ∧ c.hom ≫ S.g ≫ p = T.g := by
  have := r.epi_g
  have := s.epi_g
  have := t.epi_g
  have := s.mono_f
  have := t.mono_f
  have hi : R.f ≫ b.hom ≫ T.f ≫ c.hom ≫ S.g = 0 := by
    rw [reassoc_of% sq, S.zero, Limits.comp_zero]
  have hp : S.f ≫ c.inv ≫ T.g = 0 := by
    rw [← cancel_epi a.hom, ← Category.assoc, ← sq]
    simp
  let i := r.exact.desc _ hi
  let p := s.exact.desc _ hp
  have f : R.g ≫ i = b.hom ≫ T.f ≫ c.hom ≫ S.g := r.exact.g_desc _ _
  have g : S.g ≫ p = c.inv ≫ T.g := s.exact.g_desc _ _
  have z : i ≫ p = 0 := by rw [← cancel_epi R.g, ← Category.assoc, f]; simp [g]
  have mono : Mono i := by
    refine Preadditive.mono_of_cancel_zero i fun {A} x hx ↦ ?_
    obtain ⟨V, e, epi, y, eq⟩ := surjective_up_to_refinements_of_epi R.g x
    have hy : (y ≫ b.hom ≫ T.f ≫ c.hom) ≫ S.g = 0 := by
      rw [Category.assoc, Category.assoc, Category.assoc, ← f, ← Category.assoc y, ← eq,
        Category.assoc, hx, Limits.comp_zero]
    let w := s.exact.lift _ hy
    have hw : w ≫ S.f = y ≫ b.hom ≫ T.f ≫ c.hom := s.exact.lift_f _ _
    have yy : y = w ≫ a.inv ≫ R.f := by
      rw [← cancel_mono (b.hom ≫ T.f ≫ c.hom), Category.assoc w, Category.assoc a.inv, sq,
        Iso.inv_hom_id_assoc, hw]
    rw [← cancel_epi e, eq, yy]
    simp
  have epi : Epi p := by
    have : Epi (S.g ≫ p) := by rw [g]; infer_instance
    exact epi_of_epi S.g p
  refine ⟨i, p, z, ShortComplex.ShortExact.mk' ?_ mono epi, by rw [g, Iso.hom_inv_id_assoc]⟩
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A x hx
  change x ≫ p = 0 at hx
  obtain ⟨V, e, ee, y, eq⟩ := surjective_up_to_refinements_of_epi S.g x
  have hy : (y ≫ c.inv) ≫ T.g = 0 := by
    rw [Category.assoc, ← g, ← Category.assoc, ← eq, Category.assoc, hx, Limits.comp_zero]
  refine ⟨V, e, ee, t.exact.lift _ hy ≫ b.inv ≫ R.g, ?_⟩
  change e ≫ x = _ ≫ i
  rw [eq, Category.assoc, Category.assoc, f, Iso.inv_hom_id_assoc,
    t.exact.lift_f_assoc, Category.assoc, Iso.inv_hom_id_assoc]

variable {X : Scheme.{u}} {I J : X.IdealSheafData}

theorem iso_sheafMul (I : X.IdealSheafData) (d : J.IsEffectiveCartier) :
    IsIso (I.sheafMul J) := by
  let e : I.sheaf ⊗ J.sheaf ≅ (I * J).sheaf :=
    SheafOfModules.tensorUnderlyingIso (R := X.sheaf) I.sheaf J.sheaf ≪≫
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf I.sheaf J.sheaf).symm ≪≫
    tensorProductSheafIso I d
  have eq : I.sheafMul J = e.hom := by
    unfold e tensorProductSheafIso
    erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_hom, Iso.inv_hom_id_assoc]
    unfold sheafMul
    erw [Adjunction.homEquiv_counit,
      TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app X.sheaf (I * J).sheaf]
    rfl
  rw [eq]
  infer_instance

private theorem unit_tensor {C : Type*} [Category* C] [MonoidalCategory C]
    {A B : C} (f : A ⟶ 𝟙_ C) (g : B ⟶ 𝟙_ C) :
    A ◁ g ≫ (ρ_ A).hom ≫ f ≫ 𝟙 _ = (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom := by
  rw [Category.comp_id, tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality]

theorem cartier_layer (e : I.IsEffectiveCartier) (d : J.IsEffectiveCartier) :
    ∃ (i : I.sheaf ⊗ J.pushforwardSubscheme ⟶ (I * J).pushforwardSubscheme)
      (p : (I * J).pushforwardSubscheme ⟶ I.pushforwardSubscheme) (z : i ≫ p = 0),
      (ShortComplex.mk i p z).ShortExact ∧
      (I * J).toPushforwardSubscheme ≫ p = I.toPushforwardSubscheme := by
  have := iso_sheafMul I d
  have lf : I.sheaf.IsLocallyFree := by rw [← e.toInvertibleSheaf_obj]; infer_instance
  have ft : I.sheaf.IsFiniteType := by rw [← e.toInvertibleSheaf_obj]; infer_instance
  obtain ⟨i, p, z, ex, eq⟩ := cokernel_extension
    (J.shortExact_tensor_toPushforwardSubscheme I.sheaf)
    (I * J).shortExact_toPushforwardSubscheme I.shortExact_toPushforwardSubscheme
    (asIso (I.sheafMul J)) (ρ_ I.sheaf) (Iso.refl _) (by
      change I.sheaf ◁ J.sheafι ≫ (ρ_ I.sheaf).hom ≫ I.sheafι ≫ 𝟙 _ =
        I.sheafMul J ≫ (I * J).sheafι
      rw [sheafMul_sheafι]
      exact unit_tensor (C := X.Modules) I.sheafι J.sheafι)
  exact ⟨i, p, z, ex, (Category.id_comp _).symm.trans eq⟩

end Surfaces.Eff
