/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Powers
public import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis

/-! # Local frames for pullback and descent

This file works for arbitrary morphisms. We refine the preimage of a trivializing affine
by affine opens before applying base change on sections.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules MonoidalCategory

variable {X Y : Scheme.{u}} (L : InvertibleSheaf X) {U V : X.Opens}

/-- A local frame of a line bundle. -/
@[expose] def Generates (s : Γ(L.obj, U)) : Prop :=
  U ≤ L.obj.nonvanishingLocus s

theorem affine_frame (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ IsAffineOpen V ∧ ∃ s : Γ(L.obj, V), Generates L s := by
  obtain ⟨U, e, hu⟩ := exists_mem_trivialization L.obj x
  obtain ⟨V, aff, hx, le⟩ := exists_isAffineOpen_mem_and_subset hu
  refine ⟨V, hx, aff, L.obj.presheaf.map (homOfLE (show V ≤ U from le)).op
    (L.obj.trivializationGenerator e), ?_⟩
  unfold Generates
  rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator]
  exact le_inf le_rfl le

theorem frame_trivial {s : Γ(L.obj, ⊤)} (hs : Generates L s) : mk L = 1 := by
  let f : 𝟙_ X.Modules ⟶ L.obj := L.obj.unitHomEquivTop.symm s
  have fe : f.app ⊤ (1 : Γ(X, ⊤)) = s := by
    have h := L.obj.unitHomEquivTop.apply_symm_apply s
    rw [unitHomEquivTop_apply] at h
    exact h
  have : IsIso f := by
    apply isIso_of_forall_exists_bijective_smul f
    intro x
    refine ⟨⊤, trivial, (1 : Γ(X, ⊤)), ?_⟩
    rw [fe]
    simpa only [Category.comp_id] using (le_nonvanishingLocus_iff s (𝟙 _)).mp hs
  exact mk_eq_one_iff.mpr ⟨(asIso f).symm⟩

variable {L}

theorem Generates.restrict {s : Γ(L.obj, U)} (hs : Generates L s) (i : V ⟶ U) :
    Generates L (L.obj.presheaf.map i.op s) := by
  unfold Generates
  rw [nonvanishingLocus_map]
  exact le_inf le_rfl (i.le.trans hs)

theorem Generates.unit_smul {s : Γ(L.obj, U)} (hs : Generates L s) (a : Γ(X, U)ˣ) :
    Generates L ((a : Γ(X, U)) • s) := by
  unfold Generates
  rw [nonvanishingLocus_smul, X.basicOpen_of_isUnit a.isUnit]
  exact le_inf le_rfl hs

theorem Generates.power {s : Γ(L.obj, U)} (hs : Generates L s) (d : ℕ) :
    Generates (Ample.power L d) (tensorPowSection s d) := by
  have := Ample.inv_pow L d
  refine (le_nonvanishingLocus_iff _ (𝟙 U)).mpr ?_
  simpa only [Category.comp_id] using bijective_smul_tensorPowSection s (by
    simpa only [Category.comp_id] using (le_nonvanishingLocus_iff _ (𝟙 U)).mp hs) d

theorem Generates.coeff {s : Γ(L.obj, U)} (hs : Generates L s) (t : Γ(L.obj, U)) :
    ∃! a : Γ(X, U), a • s = t := by
  obtain ⟨a, ha⟩ := surjective_smul_of_le_nonvanishingLocus hs t
  exact ⟨a, ha, fun _ hb ↦ injective_smul_of_le_nonvanishingLocus hs (hb.trans ha.symm)⟩

/-- A local frame stays a frame for an arbitrary morphism. -/
theorem Generates.pull {s : Γ(L.obj, U)} (hs : Generates L s)
    (aff : IsAffineOpen U) (g : Y ⟶ X) :
    Generates ((InvertibleSheaf.pullback g).obj L) (g.pullbackSections L.obj U s) := by
  intro y hy
  obtain ⟨V, affV, hv, le⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ g ⁻¹ᵁ U from hy)
  change V ≤ g ⁻¹ᵁ U at le
  let P := (Scheme.Modules.pullback g).obj L.obj
  let _ : Algebra Γ(X, U) Γ(Y, V) := (g.appLE U V le).hom.toAlgebra
  let _ : Module Γ(X, U) Γ(P, V) := Module.compHom _ (algebraMap Γ(X, U) Γ(Y, V))
  have : IsScalarTower Γ(X, U) Γ(Y, V) Γ(P, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  let φ : Γ(L.obj, U) →ₗ[Γ(X, U)] Γ(P, V) :=
    { toFun := g.pullbackSectionsLE L.obj U V le
      map_add' := map_add _
      map_smul' := (g.pullbackSectionsLE L.obj U V le).map_smulₛₗ }
  have base := g.isBaseChange_pullbackSectionsLE L.obj aff affV le
    (fun _ ↦ rfl) φ fun _ ↦ rfl
  have span (z : Γ(P, V)) : ∃ r : Γ(Y, V), r • φ s = z := by
    induction z using base.inductionOn with
    | tmul m =>
      obtain ⟨r, rfl⟩ := surjective_smul_of_le_nonvanishingLocus hs m
      exact ⟨algebraMap Γ(X, U) Γ(Y, V) r, (φ.map_smul r s).symm⟩
    | smul r m ih =>
      obtain ⟨a, rfl⟩ := ih
      exact ⟨r * a, mul_smul _ _ _⟩
    | add m n ih jh =>
      obtain ⟨a, rfl⟩ := ih
      obtain ⟨b, rfl⟩ := jh
      exact ⟨a + b, add_smul _ _ _⟩
  obtain ⟨z, hz⟩ := exists_mem_nonvanishingLocus_of_isAffineOpen P affV hv
  obtain ⟨r, rfl⟩ := span z
  change y ∈ P.nonvanishingLocus (r • g.pullbackSectionsLE L.obj U V le s) at hz
  rw [nonvanishingLocus_smul, Scheme.Hom.pullbackSectionsLE_apply,
    nonvanishingLocus_map] at hz
  exact hz.2.2

theorem Generates.unit_image {s : Γ(L.obj, U)} (hs : Generates L s)
    (e : L.obj ≅ 𝟙_ X.Modules) :
    IsUnit (show Γ(X, U) from e.hom.app U s) := by
  have gen : U ≤ (𝟙_ X.Modules).nonvanishingLocus (e.hom.app U s) := by
    rw [nonvanishingLocus_hom_app]
    exact hs
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus gen (1 : Γ(X, U))
  exact isUnit_iff_exists_inv'.mpr ⟨r, hr⟩

/-- A compatible choice of local frames gives a global trivialization. -/
theorem glue_frames {ι : Type*} (U : ι → X.Opens) (cover : ⊤ ≤ iSup U)
    (s : ∀ i, Γ(L.obj, U i)) (gen : ∀ i, Generates L (s i))
    (compat : ∀ i j,
      L.obj.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i) =
      L.obj.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j)) : mk L = 1 := by
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨L.obj.presheaf, L.obj.isSheaf⟩
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' U ⊤ (fun i ↦ (U i).leTop) cover s compat
  apply frame_trivial L (s := t)
  refine cover.trans (iSup_le fun i ↦ ?_)
  have he : L.obj.presheaf.map (U i).leTop.op t = s i := ht i
  have g := gen i
  unfold Generates at g
  rw [← he, nonvanishingLocus_map] at g
  exact g.trans inf_le_right

end Surfaces.Eff
