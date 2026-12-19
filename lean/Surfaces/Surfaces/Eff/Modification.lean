/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FieldLimit
public import Surfaces.Red.Frobenius.Descent

/-! # Descent and base change of modifications

A surjective flat integral projection between integral schemes has just one
point over the generic point. A dense open isomorphism upstairs therefore
contains the full preimage of some dense open downstairs.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits Order

namespace FieldLimit

variable {R S A Y : Scheme.{u}} {v : R ⟶ S} {m : R ⟶ A} {μ : S ⟶ Y} {g : A ⟶ Y}

theorem integral_descend (f : R ⟶ S) [IsIntegral R] [Surjective f] [Flat f] :
    IsIntegral S := by
  have := reduced_descent f
  have := f.surjective.irreducibleSpace f.continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem pull_integral (sq : IsPullback v m μ g) [IsIntegral R] [Flat g] [Surjective g] :
    IsIntegral S := by
  have : Flat v := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Surjective v := MorphismProperty.of_isPullback sq.flip inferInstance
  exact integral_descend v

/-- Incomparability for integral morphisms, in terms of codimensions.
This uses only the inequality in the affine coheight argument. -/
theorem coheight_le [IsIntegralHom g] (x : A) : coheight x ≤ coheight (g x) := by
  obtain ⟨U, hu, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := g x) (U := ⊤) trivial
  have hv := hu.preimage g
  let := (g.app U).hom.toAlgebra
  have : Algebra.IsIntegral Γ(Y, U) Γ(A, g ⁻¹ᵁ U) := ⟨g.isIntegral_app U hu⟩
  let a : Spec Γ(A, g ⁻¹ᵁ U) := hv.primeIdealOf ⟨x, hx⟩
  let b : Spec Γ(Y, U) := hu.primeIdealOf ⟨g x, hx⟩
  have eq : a.asIdeal.under Γ(Y, U) = b.asIdeal := by
    have e := IsAffineOpen.comap_primeIdealOf_appLE U hu (g ⁻¹ᵁ U) hv le_rfl hx
    rw [Scheme.Hom.appLE_eq_app] at e
    exact congrArg PrimeSpectrum.asIdeal e
  have e₁ : hv.fromSpec a = x := hv.fromSpec_primeIdealOf _
  have e₂ : hu.fromSpec b = g x := hu.fromSpec_primeIdealOf _
  have e₃ := coheight_eq_of_isOpenImmersion hv.fromSpec (x := a)
  have e₄ := coheight_eq_of_isOpenImmersion hu.fromSpec (x := b)
  rw [e₁] at e₃
  rw [e₂] at e₄
  rw [e₃, e₄, ← idealHeight_eq_coheight, ← idealHeight_eq_coheight, ← eq]
  exact Ideal.height_le_height_under_of_isIntegral _

theorem shrink (g : A ⟶ Y) [IsIntegralHom g] [IrreducibleSpace A] [IrreducibleSpace Y]
    {U : A.Opens} (hu : Dense (U : Set A)) :
    ∃ V : Y.Opens, Dense (V : Set Y) ∧ g ⁻¹ᵁ V ≤ U := by
  let V : Y.Opens := ⟨(g '' (U : Set A)ᶜ)ᶜ, (g.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨V, V.isOpen.dense ⟨genericPoint Y, ?_⟩, ?_⟩
  · rintro ⟨x, hx, eq⟩
    have h := coheight_le (g := g) x
    rw [eq, coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint] at h
    have e := TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
      (coheight_eq_zero.mp (le_bot_iff.mp h))
    have : Nonempty U := hu.nonempty.to_subtype
    exact hx (e.symm ▸ Scheme.genericPoint_mem U)
  · intro x hx
    exact by_contra fun h ↦ hx ⟨x, h, rfl⟩

theorem restrict_square (sq : IsPullback v m μ g) (V : Y.Opens) :
    ∃ u, IsPullback (m ∣_ g ⁻¹ᵁ V) u (g ∣_ V) (μ ∣_ V) := by
  have t := (isPullback_morphismRestrict m (g ⁻¹ᵁ V)).paste_vert sq.flip
  rw [← morphismRestrict_ι] at t
  exact ⟨_, t.of_bot' (isPullback_morphismRestrict μ V)⟩

theorem descend_modification (sq : IsPullback v m μ g) [IsIntegral R] [IsIntegral A]
    [IsModification m] [IsIntegralHom g] [Flat g] [Surjective g] : IsModification μ := by
  have := pull_integral sq
  have := g.surjective.irreducibleSpace g.continuous
  have : IsProper μ := MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip ⟨⟨inferInstance, inferInstance⟩,
      inferInstance⟩ inferInstance
  obtain ⟨U, hu, -, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := m)
  obtain ⟨V, hv, le⟩ := shrink g hu
  have : Surjective μ := by
    have : Surjective (v ≫ μ) := by rw [sq.w]; infer_instance
    exact ⟨fun y ↦ let ⟨r, e⟩ := (v ≫ μ).surjective y; ⟨v r, e⟩⟩
  refine ⟨⟨V, hv, (μ ⁻¹ᵁ V).isOpen.dense (hv.nonempty.preimage μ.surjective), ?_⟩⟩
  have i : IsIso (m ∣_ g ⁻¹ᵁ V) :=
    IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) iso le
  obtain ⟨_, t⟩ := restrict_square sq V
  have : Surjective (g ∣_ V) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict g V).flip inferInstance
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms _)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) t
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ i

theorem base_modification (sq : IsPullback v m μ g) [IsIntegral R] [IsIntegral A]
    [IsModification μ] [Surjective g] : IsModification m := by
  have : IsProper m := MorphismProperty.of_isPullback sq inferInstance
  have : Surjective m := MorphismProperty.of_isPullback sq inferInstance
  obtain ⟨U, hu, -, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := μ)
  obtain ⟨_, t⟩ := restrict_square sq U
  have := g.surjective.irreducibleSpace g.continuous
  have h := hu.nonempty.preimage g.surjective
  exact ⟨⟨g ⁻¹ᵁ U, (g ⁻¹ᵁ U).isOpen.dense h, (m ⁻¹ᵁ g ⁻¹ᵁ U).isOpen.dense
    (h.preimage m.surjective), t.isIso_fst_of_isIso⟩⟩

end FieldLimit

end Surfaces.Eff
