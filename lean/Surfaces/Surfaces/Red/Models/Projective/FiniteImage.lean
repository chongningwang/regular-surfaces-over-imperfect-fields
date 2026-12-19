/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Relative normalization of a projective image -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.LinearSystem

universe u

variable {X Y : Scheme.{u}} {k : Type u} [Field k]

/-- Restriction to a nonempty affine open embeds the relative integral
closure in a finite module over the target affine coordinate ring. -/
theorem finite_image (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (f : X ⟶ Y) [IsIntegral X] [IsProper f] : IsFinite f.fromNormalization := by
  refine f.isFinite_fromNormalization_iff.mpr fun U hU ↦ ?_
  let _ := (f.app U).hom.toAlgebra
  let _ := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType k Γ(Y, U) := π.finiteType_ΓSpecIso_inv_comp_appLE hU
  have := TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType k Γ(Y, U)
  by_cases he : Nonempty (f ⁻¹ᵁ U)
  · obtain ⟨x, hx⟩ := he
    obtain ⟨V, hV, hv, le⟩ := exists_isAffineOpen_mem_and_subset hx
    have : Nonempty V := ⟨⟨x, hv⟩⟩
    let _ := (f.appLE U V le).hom.toAlgebra
    have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV le
    have := TauCeti.Ring.IsNagata.finite_integralClosure (R := Γ(Y, U)) Γ(X, V)
    let r : Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y, U)] Γ(X, V) :=
      { (X.presheaf.map (homOfLE le).op).hom with commutes' := fun _ ↦ rfl }
    let j := (r.comp (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)).val).codRestrict
      (integralClosure Γ(Y, U) Γ(X, V)) (fun z ↦ _root_.IsIntegral.map r z.property)
    apply Module.Finite.of_injective j.toLinearMap
    intro a b h
    exact Subtype.ext (map_injective_of_isIntegral X (homOfLE le)
      (congrArg Subtype.val (show j a = j b from h)))
  · have empty : f ⁻¹ᵁ U = ⊥ := bot_unique fun x hx ↦ (he ⟨⟨x, hx⟩⟩).elim
    have : Subsingleton Γ(X, f ⁻¹ᵁ U) := by rw [empty]; infer_instance
    infer_instance

/-- A projective coordinate with affine inverse image gives quasi-finiteness
on that inverse image by properness. -/
theorem quasi (f : X ⟶ Y) [IsProper f] {V : Y.Opens} (aff : IsAffineOpen V)
    (pre : IsAffineOpen (f ⁻¹ᵁ V)) (x : X) (hx : f x ∈ V) : f.QuasiFiniteAt x := by
  have : IsAffine V := aff
  have : IsAffine (f ⁻¹ᵁ V) := pre
  have : IsFinite (f ∣_ V) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, isAffineHom_of_isAffine _⟩
  have h := (f ∣_ V).quasiFiniteAt (⟨x, hx⟩ : f ⁻¹ᵁ V)
  erw [← Scheme.Hom.quasiFiniteAt_comp_iff (g := V.ι), morphismRestrict_ι,
    Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion] at h
  exact h

/-- A map into an affine chart from a scheme whose global functions form
a field is constant on points. -/
theorem constant (g : X ⟶ Y) (field : IsField Γ(X, ⊤)) {V : Y.Opens}
    (aff : IsAffineOpen V) (mem : ∀ x, g x ∈ V) (x z : X) : g x = g z := by
  let _ : Field Γ(X, ⊤) := field.toField
  have : IsAffine V := aff
  have le : Set.range g ⊆ Set.range V.ι := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨_, mem y⟩, rfl⟩
  let a := IsOpenImmersion.lift V.ι g le
  have eq : a x = a z := by
    apply V.toScheme.toSpecΓ.injective
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Scheme.toSpecΓ_naturality]
    have : Subsingleton (Spec Γ(X, ⊤)) :=
      inferInstanceAs (Subsingleton (Spec (.of ↥Γ(X, ⊤))))
    exact congrArg (Spec.map a.appTop) (Subsingleton.elim _ _)
  rw [← IsOpenImmersion.lift_fac V.ι g le]
  exact congrArg V.ι eq

/-- Zariski's main theorem identifies the complement of a single image point
once all points outside its fibre have quasi-finite neighbourhoods. -/
theorem away (f : X ⟶ Y) [IsProper f] (p : f.normalization) (cl : IsClosed {p})
    (q : ∀ x, f.toNormalization x ≠ p → f.QuasiFiniteAt x) :
    ∃ U : f.normalization.Opens, (U : Set f.normalization)ᶜ = {p} ∧
      IsIso (f.toNormalization ∣_ U) := by
  obtain ⟨W, iso, eq⟩ := f.exists_isIso_morphismRestrict_toNormalization
  let U : f.normalization.Opens := ⟨{p}ᶜ, cl.isOpen_compl⟩
  refine ⟨U, compl_compl _, ?_⟩
  have le : U ≤ W := by
    intro y hy
    obtain ⟨x, rfl⟩ := f.toNormalization.surjective y
    exact (Set.ext_iff.mp eq x).mpr (q x hy)
  exact IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) iso le

set_option backward.isDefEq.respectTransparency false in
/-- The relative normalization has all regular functions on the inverse
image of each affine chart, since properness makes them integral. -/
theorem functions (f : X ⟶ Y) [IsProper f] {V : Y.Opens} (aff : IsAffineOpen V) :
    IsIso (f.toNormalization.app (f.fromNormalization ⁻¹ᵁ V)) := by
  have : IsAffine V := aff
  have int := isIntegral_appTop_of_universallyClosed (f ∣_ V)
  rw [morphismRestrict_appTop, CommRingCat.hom_comp,
    RingHom.isIntegral_respectsIso.cancel_right_isIso] at int
  change (f.app (V.ι ''ᵁ ⊤)).hom.IsIntegral at int
  rw [Scheme.Opens.ι_image_top] at int
  let _ := (f.app V).hom.toAlgebra
  let j := (integralClosure Γ(Y, V) Γ(X, f ⁻¹ᵁ V)).val.toRingHom
  have : IsIso (CommRingCat.ofHom j) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact ⟨fun _ _ e ↦ Subtype.ext e, fun z ↦ ⟨⟨z, int z⟩, rfl⟩⟩
  rw [f.toNormalization_app_preimage ⟨V, aff⟩, isIso_comp_left_iff, isIso_comp_right_iff]
  exact this

end Surfaces.Red.LinearSystem
