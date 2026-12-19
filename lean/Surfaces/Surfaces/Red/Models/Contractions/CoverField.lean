/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.Finite
public import TauCeti.AlgebraicGeometry.Normalization.Normal
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import Mathlib.RingTheory.Localization.Integral

/-! # The generic point of the normalization in a finite field extension -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Conic

universe u

variable {L : Type u} [Field L] {X : Scheme.{u}} [IsIntegral X]

private theorem generic_factor (g : Spec (.of L) ⟶ X) [IsDominant g] :
    ∃ v : X.functionField ⟶ CommRingCat.of L,
      Spec.map v ≫ X.fromSpecStalk (genericPoint X) = g := by
  have e : g (IsLocalRing.closedPoint L) = genericPoint X :=
    (congrArg g (Subsingleton.elim _ (genericPoint _))).trans g.genericPoint_eq_of_isDominant
  change ∃ v : X.presheaf.stalk (genericPoint X) ⟶ CommRingCat.of L,
    Spec.map v ≫ X.fromSpecStalk (genericPoint X) = g
  rw [← e]
  exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk g⟩

private theorem in_range (v : X.functionField ⟶ CommRingCat.of L)
    (g : Spec (.of L) ⟶ X) (e : Spec.map v ≫ X.fromSpecStalk (genericPoint X) = g)
    (U : X.Opens) (mem : genericPoint X ∈ U) (V : (Spec (.of L)).Opens) [Nonempty V]
    (le : V ≤ g ⁻¹ᵁ U) (x : L) (a : Γ(X, U))
    (ha : g.appLE U V le a = (Spec (.of L)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
      ((Scheme.ΓSpecIso (.of L)).inv x)) :
    ∃ b, v b = x := by
  subst g
  refine ⟨X.presheaf.germ U _ mem a, ?_⟩
  have nat : (Scheme.ΓSpecIso X.functionField).inv ≫ (Spec.map v).app ⊤ =
      v ≫ (Scheme.ΓSpecIso (.of L)).inv := (Scheme.ΓSpecIso_inv_naturality _).symm
  have key : (Spec.map v ≫ X.fromSpecStalk (genericPoint X)).app U =
      X.presheaf.germ U _ mem ≫ v ≫ (Scheme.ΓSpecIso (.of L)).inv ≫
        (Spec (.of L)).presheaf.map (homOfLE le_top).op := by
    rw [Scheme.Hom.comp_app, Scheme.fromSpecStalk_app mem, Category.assoc, Category.assoc,
      Scheme.Hom.naturality, reassoc_of% nat]
    rfl
  rw [Scheme.Hom.appLE, key, Category.assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp] at ha
  have eq : V = ⊤ := by
    obtain ⟨y, hy⟩ := ‹Nonempty V›
    exact top_unique fun z _ ↦ (Subsingleton.elim y z) ▸ hy
  have : IsIso ((Spec (.of L)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) := by
    rw [show homOfLE (le_top : V ≤ ⊤) = eqToHom eq from Subsingleton.elim _ _,
      eqToHom_op, eqToHom_map]
    infer_instance
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L)).inv).1
  apply (ConcreteCategory.bijective_of_isIso
    ((Spec (.of L)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op)).1
  exact ha

/-- The field used for normalization is exactly the function field upstairs.
On a nonempty affine open, the image contains the integral closure and hence
all its fractions. -/
theorem normalization_generic (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L]
    [Algebra X.functionField L] [FiniteDimensional X.functionField L] :
    let f := Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫
      X.fromSpecStalk (genericPoint X)
    ∃ e : Spec (.of L) ≅ Spec f.normalization.functionField,
      e.hom ≫ f.normalization.fromSpecStalk (genericPoint f.normalization) = f.toNormalization := by
  intro f
  obtain ⟨v, fac⟩ := generic_factor f.toNormalization
  obtain ⟨_, ⟨U, hu, rfl⟩, mem, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint X)) isOpen_univ
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  let _ := (f.app U).hom.toAlgebra
  let _ : Algebra Γ(X, U) L :=
    ((algebraMap X.functionField L).comp (algebraMap Γ(X, U) X.functionField)).toAlgebra
  have : IsScalarTower Γ(X, U) X.functionField L := .of_algebraMap_eq' rfl
  have := functionField_isFractionRing_of_isAffineOpen X U hu
  have := IsIntegralClosure.isFractionRing_of_finite_extension Γ(X, U) X.functionField L
    (integralClosure Γ(X, U) L)
  have top : f ⁻¹ᵁ U = ⊤ := by
    rw [show f = _ from rfl, Scheme.Hom.comp_preimage, Scheme.fromSpecStalk_preimage_eq_top mem,
      Scheme.Hom.preimage_top]
  have : Nonempty (f ⁻¹ᵁ U) := by rw [top]; infer_instance
  have le : f ⁻¹ᵁ U ≤ f.toNormalization ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ U := by
    simp [← Scheme.Hom.comp_preimage]
  have m : genericPoint f.normalization ∈ f.fromNormalization ⁻¹ᵁ U := by
    obtain ⟨z, hz⟩ := ‹Nonempty (f ⁻¹ᵁ U)›
    exact (genericPoint_specializes (f.toNormalization z)).mem_open
      (f.fromNormalization ⁻¹ᵁ U).isOpen (le hz)
  have contains (x : integralClosure Γ(X, U) L) : ∃ b, v b = (x : L) := by
    let a := (Scheme.algEquivAppPreimageSpecExtension L (U := U)).mapIntegralClosure x
    refine in_range v _ fac _ m _ le _ ((f.normalizationObjIso hu).inv a) ?_
    rw [← f.normalizationObjIso_hom_val hu, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
    exact Scheme.algEquivAppPreimageSpecExtension_apply L x.val
  have : IsIso v := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨v.hom.injective, fun z ↦ ?_⟩
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (integralClosure Γ(X, U) L) z
    obtain ⟨a', ha⟩ := contains a
    obtain ⟨b', hb⟩ := contains b
    refine ⟨a' / b', ?_⟩
    change v.hom (a' / b') = z
    rw [map_div₀, show v.hom a' = a.val from ha, show v.hom b' = b.val from hb]
    exact hab
  exact ⟨asIso (Spec.map v), fac⟩

end Surfaces.Red.Conic
