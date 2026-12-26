/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SteinFiber
public import Surfaces.Eff.SteinModification

/-! # Connected closed fibers of contractions to curves -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff.Stein

universe u

variable {X B : Scheme.{u}}

/-- Shrink an affine chart to remove all the other zeros of a function. -/
theorem chart [IsIntegral B] [IsNoetherian B] (dim : topologicalKrullDim B = 1)
    (b : B) (cl : IsClosed {b}) :
    ∃ (V : B.Opens) (_ : IsAffineOpen V) (hb : b ∈ V) (t : Γ(V, ⊤)),
      ∀ y : V, y ∈ V.toScheme.basicOpen t ↔ y ≠ ⟨b, hb⟩ := by
  have ne : genericPoint B ≠ b := by
    intro eq
    have all (y : B) : y = b :=
      (genericPoint_specializes y).mem_closed cl (show genericPoint B ∈ ({b} : Set B) from eq)
    have sub : Subsingleton B := ⟨fun x y ↦ (all x).trans (all y).symm⟩
    exact one_ne_zero
      (dim.symm.trans (TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr sub))
  obtain ⟨U, hu, bu, -⟩ := exists_isAffineOpen_mem_and_subset
    (show b ∈ (⊤ : B.Opens) from trivial)
  have : Nonempty U := ⟨⟨b, bu⟩⟩
  let T : B.Opens := ⟨{b}ᶜ, cl.isOpen_compl⟩
  obtain ⟨r, le, hit⟩ := hu.exists_basicOpen_le (V := T) ⟨genericPoint B, ne⟩
    (Scheme.genericPoint_mem U)
  have closed : IsClosed ((T : Set B) ∩ (B.basicOpen r : Set B)ᶜ) :=
    Scheme.isClosed_of_isLocallyClosed_of_genericPoint_notMem dim.le
      ⟨_, _, T.isOpen, (B.basicOpen r).isOpen.isClosed_compl, rfl⟩ fun h ↦ h.2 hit
  let W : B.Opens := ⟨_, closed.isOpen_compl⟩
  obtain ⟨V, hv, bv, sub⟩ := exists_isAffineOpen_mem_and_subset
    (show b ∈ U ⊓ W from ⟨bu, fun h ↦ h.1 rfl⟩)
  let i : V ⟶ U := homOfLE (fun _ h ↦ (sub h).1)
  let t := B.presheaf.map i.op r
  refine ⟨V, hv, bv, V.topIso.inv t, fun y ↦ ?_⟩
  have e := V.ι_image_basicOpen_topIso_inv t
  rw [← V.ι.preimage_image_eq (V.toScheme.basicOpen _), e]
  change y.val ∈ B.basicOpen (B.presheaf.map i.op r) ↔ _
  rw [Scheme.basicOpen_res]
  exact ⟨fun h eq ↦ le h.2 (congrArg Subtype.val eq),
    fun h ↦ ⟨y.property, by_contra fun out ↦
      (sub y.property).2 ⟨fun eq ↦ h (Subtype.ext eq), out⟩⟩⟩

/-- Chow's lemma lets us apply the cohomology argument on a projective cover.
Normality ensures that the cover has the same global functions. -/
theorem affine [IsIntegral X] [IsNormalScheme X] [IsAffine B] [IsNoetherian B]
    (g : X ⟶ B) [IsContraction g] (b : B) (t : Γ(B, ⊤))
    (loc : ∀ y : B, y ∈ B.basicOpen t ↔ y ≠ b) :
    _root_.IsPreconnected (g ⁻¹' {b}) := by
  let R := Γ(B, ⊤)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top B⟩
  obtain ⟨Z, over, q, con, sur, proj, eq⟩ := projective_cover (g ≫ B.isoSpec.hom)
  have := finite_cohomology_of_isProjectiveOver R (unit Z) 1
  let _ : Algebra R Γ(Z, ⊤) :=
    ((Z.baseRingToStructurePresheaf R).app (Opposite.op ⊤)).hom.toAlgebra
  have tower : IsScalarTower R Γ(Z, ⊤) (Cohomology (unit Z) 1) :=
    isScalarTower_cohomology R Z (unit Z) 1
  have : _root_.IsNoetherian Γ(Z, ⊤) (Cohomology (unit Z) 1) :=
    isNoetherian_of_tower R inferInstance
  have : IsIso (q ≫ g).appTop := IsContraction.isIso_app (f := q ≫ g) ⊤
  have h := (principal (q ≫ g) b t loc).image q q.continuous.continuousOn
  change _root_.IsPreconnected (q '' (q ⁻¹' (g ⁻¹' {b}))) at h
  rwa [Set.image_preimage_eq _ q.surjective] at h

theorem connected [IsIntegral X] [IsNormalScheme X] [IsIntegral B] [IsNoetherian B]
    (g : X ⟶ B) [IsContraction g] (dim : topologicalKrullDim B = 1)
    (b : B) (cl : IsClosed {b}) : _root_.IsPreconnected (g ⁻¹' {b}) := by
  obtain ⟨V, hv, hb, t, loc⟩ := chart dim b cl
  let W := g ⁻¹ᵁ V
  have : IsAffine V.toScheme := hv
  have := isNoetherian_of_finiteType V.ι
  have : Nonempty W.toScheme := by
    obtain ⟨x, hx⟩ := g.surjective b
    exact ⟨⟨x, show g x ∈ V from hx.symm ▸ hb⟩⟩
  have := isIntegral_of_isOpenImmersion W.ι
  have := IsNormalScheme.of_isOpenImmersion W.ι
  have h := (affine (g ∣_ V) ⟨b, hb⟩ t loc).image W.ι W.ι.continuous.continuousOn
  have eq : W.ι '' ((g ∣_ V) ⁻¹' {⟨b, hb⟩}) = g ⁻¹' {b} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (morphismRestrict_base_coe g V z).symm.trans
        (congrArg Subtype.val (show (g ∣_ V) z = ⟨b, hb⟩ from hz))
    · intro hx
      let z : W := ⟨x, show g x ∈ V from (show g x = b from hx).symm ▸ hb⟩
      exact ⟨z, Subtype.ext ((morphismRestrict_base_coe g V z).trans hx), rfl⟩
  rwa [eq] at h

end Surfaces.Eff.Stein
