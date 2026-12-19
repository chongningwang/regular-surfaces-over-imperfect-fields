/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Theory
public import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-! # Positivity of ample classes on integral proper curves -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Red.Ample

universe u

variable {X Y : Scheme.{u}} (g : Y ⟶ X) [IsAffineHom g] (M : X.Modules)
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

theorem generator {U : X.Opens} (aff : IsAffineOpen U) {s : Γ(M, U)}
    (gen : U ≤ M.nonvanishingLocus s) :
    g ⁻¹ᵁ U ≤ ((pullback g).obj M).nonvanishingLocus (g.pullbackSections M U s) := by
  let V := g ⁻¹ᵁ U
  let P := (pullback g).obj M
  have : M.IsQuasicoherent := InvertibleSheaf.isQuasicoherent_obj ⟨M, ‹_›⟩
  let _ : Algebra Γ(X, U) Γ(Y, V) := (g.appLE U V le_rfl).hom.toAlgebra
  let _ : Module Γ(X, U) Γ(P, V) := Module.compHom _ (algebraMap Γ(X, U) Γ(Y, V))
  have : IsScalarTower Γ(X, U) Γ(Y, V) Γ(P, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  let φ : Γ(M, U) →ₗ[Γ(X, U)] Γ(P, V) :=
    { toFun := g.pullbackSectionsLE M U V le_rfl
      map_add' := map_add _
      map_smul' := (g.pullbackSectionsLE M U V le_rfl).map_smulₛₗ }
  have base := g.isBaseChange_pullbackSectionsLE M aff (aff.preimage g) le_rfl
    (fun _ ↦ rfl) φ fun _ ↦ rfl
  have span (z : Γ(P, V)) : ∃ r : Γ(Y, V), r • φ s = z := by
    induction z using base.inductionOn with
    | tmul m =>
      obtain ⟨r, rfl⟩ := surjective_smul_of_le_nonvanishingLocus gen m
      exact ⟨algebraMap Γ(X, U) Γ(Y, V) r, (φ.map_smul r s).symm⟩
    | smul r m ih =>
      obtain ⟨a, rfl⟩ := ih
      exact ⟨r * a, mul_smul _ _ _⟩
    | add m n ih jh =>
      obtain ⟨a, rfl⟩ := ih
      obtain ⟨b, rfl⟩ := jh
      exact ⟨a + b, add_smul _ _ _⟩
  intro y hy
  obtain ⟨z, hz⟩ := exists_mem_nonvanishingLocus_of_isAffineOpen P (aff.preimage g) hy
  obtain ⟨r, rfl⟩ := span z
  change y ∈ P.nonvanishingLocus (r • g.pullbackSectionsLE M U V le_rfl s) at hz
  rw [nonvanishingLocus_smul, Scheme.Hom.pullbackSectionsLE_self] at hz
  exact hz.2

theorem locus (s : Γ(M, ⊤)) (aff : IsAffineOpen (M.nonvanishingLocus s)) :
    ((pullback g).obj M).nonvanishingLocus (g.pullbackSections M ⊤ s) =
      g ⁻¹ᵁ M.nonvanishingLocus s := by
  apply le_antisymm
  · intro y hy
    obtain ⟨U, t, hx⟩ := exists_mem_trivialization M (g y)
    let i : U ⟶ ⊤ := homOfLE le_top
    have gen := (nonvanishingLocus_trivializationGenerator t).ge
    obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus gen (M.presheaf.map i.op s)
    have hmem : y ∈ ((pullback g).obj M).nonvanishingLocus
        (g.pullbackSections M U (M.presheaf.map i.op s)) := by
      rw [← Scheme.Hom.pullbackSections_restrict, nonvanishingLocus_map]
      exact ⟨hx, hy⟩
    rw [← hr, map_smulₛₗ, nonvanishingLocus_smul] at hmem
    have hbasic : y ∈ Y.basicOpen (g.app U r) := hmem.1
    rw [← Scheme.preimage_basicOpen, basicOpen_eq_inf_nonvanishingLocus i s gen hr] at hbasic
    exact hbasic.2
  · let U := M.nonvanishingLocus s
    let i : U ⟶ ⊤ := homOfLE le_top
    have gen : U ≤ M.nonvanishingLocus (M.presheaf.map i.op s) := by
      rw [nonvanishingLocus_map]
      exact le_inf le_rfl le_rfl
    have H := generator g M aff gen
    rw [← Scheme.Hom.pullbackSections_restrict, nonvanishingLocus_map] at H
    exact H.trans inf_le_right

open TauCeti.AlgebraicGeometry.LineBundleClass

variable (k : Type u) [Field k] [Y.Over (Spec (.of k))]

include k in
/-- An affine nonempty nonvanishing locus on a positive-dimensional integral
proper scheme cannot come from a section of the trivial bundle. -/
theorem nontrivial [IsIntegral Y] [IsProper (Y ↘ Spec (.of k))]
    (dim : topologicalKrullDim Y ≠ 0) (L : InvertibleSheaf Y)
    (s : Γ(L.obj, ⊤)) (y : Y) (hy : y ∈ L.obj.nonvanishingLocus s)
    (aff : IsAffineOpen (L.obj.nonvanishingLocus s)) : mk L ≠ 1 := by
  intro eq
  obtain ⟨e⟩ := mk_eq_one_iff.mp eq
  have range : Set.range (L.obj.nonvanishingLocus (U := ⊤)) = Set.range (Y.basicOpen (U := ⊤)) := by
    rw [range_nonvanishingLocus_eq_of_iso e ⊤]
    exact congrArg Set.range (funext nonvanishingLocus_unit)
  obtain ⟨r, hr⟩ := range ▸ (show L.obj.nonvanishingLocus s ∈
    Set.range (L.obj.nonvanishingLocus (U := ⊤)) from ⟨s, rfl⟩)
  let _ := (isField_of_universallyClosed k (Y ↘ Spec (.of k))).toField
  have ne : r ≠ 0 := by
    rintro rfl
    rw [← hr, Scheme.basicOpen_zero] at hy
    exact hy
  rw [← hr, Y.basicOpen_of_isUnit (isUnit_iff_ne_zero.mpr ne)] at aff
  have : IsAffine (⊤ : Y.Opens).toScheme := aff
  have : IsAffine Y := .of_isIso Y.topIso.inv
  have : Subsingleton (Spec Γ(Y, ⊤) : Scheme) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum Γ(Y, ⊤)))
  exact dim (TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr
    Y.isoSpec.hom.homeomorph.injective.subsingleton)

variable [Y.IsCurveOver k]

theorem positive {a : LineBundleClass X} (amp : a.IsAmple) :
    0 < intersectionNumber k g a := by
  have dim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := Y) k
  have : RelativeDimensionLE 1 (Y ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr dim.le
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k (X := Y) dim.le
  let y := genericPoint Y
  obtain ⟨n, hn, L, eq, s, hy, aff⟩ := amp.exists_isAffineOpen_nonvanishingLocus (g y)
  let P := (InvertibleSheaf.pullback g).obj L
  have loc : ∃ t : Γ(P.obj, ⊤), P.obj.nonvanishingLocus t = g ⁻¹ᵁ L.obj.nonvanishingLocus s := by
    change _ ∈ Set.range (P.obj.nonvanishingLocus (U := ⊤))
    rw [range_nonvanishingLocus_eq_of_iso
      (eqToIso (InvertibleSheaf.pullback_obj_obj g L)) ⊤]
    exact ⟨_, locus g L.obj s aff⟩
  obtain ⟨t, ht⟩ := loc
  have hmem : y ∈ P.obj.nonvanishingLocus t := ht.symm ▸ (show y ∈ g ⁻¹ᵁ _ from hy)
  have haff : IsAffineOpen (P.obj.nonvanishingLocus t) := ht.symm ▸ aff.preimage g
  have ne : t ≠ 0 := by
    rintro rfl
    rw [nonvanishingLocus_zero] at hmem
    exact hmem
  have pos := lt_of_le_of_ne (P.eulerDegree_nonneg_of_ne_zero k t ne)
    (Ne.symm (mt (P.eulerDegree_eq_zero_iff_of_ne_zero k t ne).mp
      (nontrivial k (by rw [dim]; exact one_ne_zero) P t y hmem haff)))
  have hh : 0 < intersectionNumber k g (a ^ n) := by
    rw [← eq, intersectionNumber_def, pullback_mk, eulerDegree_mk]
    exact pos
  rw [intersectionNumber_pow_of_isIntegral] at hh
  exact pos_of_mul_pos_right hh (Int.natCast_nonneg _)

end Surfaces.Red.Ample
