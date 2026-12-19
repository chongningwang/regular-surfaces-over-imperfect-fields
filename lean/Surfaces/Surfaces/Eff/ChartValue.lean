/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryCommon

/-! # Testing a global function on affine charts
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

noncomputable section

variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] {X : Scheme.{u}}

/-- Value of a global function on an affine test scheme. -/
@[expose] def chartValue (f : Spec (.of A) ⟶ X) : Γ(X, ⊤) →+* A :=
  (Scheme.ΓSpecIso (.of A)).hom.hom.comp f.appTop.hom

theorem chartValue_map (f : Spec (.of A) ⟶ X) (r : A →+* B) (a : Γ(X, ⊤)) :
    chartValue (Spec.map (CommRingCat.ofHom r) ≫ f) a = r (chartValue f a) := by
  rw [chartValue, Scheme.Hom.comp_appTop]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom r)) (f.appTop a)

theorem chartValue_ext (f : Spec (.of A) ⟶ X) {a b : Γ(X, ⊤)}
    (e : chartValue f a = chartValue f b) : f.appTop a = f.appTop b :=
  (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).hom).injective e

theorem appTop_ext {ι : Type*} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (f i)] (cover : ∀ p : X, ∃ i q, f i q = p)
    {a b : Γ(X, ⊤)} (e : ∀ i, (f i).appTop a = (f i).appTop b) : a = b := by
  apply TopCat.Presheaf.section_ext X.sheaf ⊤
  intro p _
  obtain ⟨i, q, rfl⟩ := cover p
  apply (ConcreteCategory.bijective_of_isIso ((f i).stalkMap q)).injective
  erw [(f i).germ_stalkMap_apply ⊤ q trivial, (f i).germ_stalkMap_apply ⊤ q trivial]
  exact congrArg _ (e i)

theorem chartValue_constant [X.Over (Spec (.of k))] [Algebra k A]
    (f : Spec (.of A) ⟶ X) (hf : f ≫ (X ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A))) (a : k) :
    chartValue f (Scheme.Modules.baseRingToGlobalSections k X a) = algebraMap k A a := by
  rw [Scheme.Modules.baseRingToGlobalSections_apply]
  let i := Scheme.ΓSpecIso (.of k)
  change (Scheme.ΓSpecIso (.of A)).hom (f.appTop
    ((X ↘ Spec (.of k)).appTop (i.inv a))) = _
  rw [← CommRingCat.comp_apply (X ↘ Spec (.of k)).appTop f.appTop, ← Scheme.Hom.comp_appTop, hf,
    ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
  rw [← CommRingCat.comp_apply i.inv, Iso.inv_hom_id]
  rfl

end

end Surfaces.Eff
