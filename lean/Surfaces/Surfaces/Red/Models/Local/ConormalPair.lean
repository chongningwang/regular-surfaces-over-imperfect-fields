/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Local.ChartBasic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-! # The two coordinate sections on the exceptional curve -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}}

open projectiveLine

@[expose] def HasPair (P : InvertibleSheaf X) : Prop :=
  ∃ a b : Γ(P.obj, ⊤), ∀ x : X,
    x ∈ P.obj.nonvanishingLocus a ∨ x ∈ P.obj.nonvanishingLocus b

abbrev twistingOne (K : Type u) [Field K] : InvertibleSheaf (projectiveLine K) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) 1,
    inferInstance⟩

theorem coordinate_pair (K : Type u) [Field K] {Y : Scheme.{u}}
    (e : Y ⟶ projectiveLine K) [IsAffineHom e] :
    HasPair ((InvertibleSheaf.pullback e).obj (twistingOne K)) := by
  let A := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)
  let L := twistingOne K
  let s : Fin 2 → Γ(L.obj, ⊤) := fun i ↦
    Proj.toTwistingSheaf A (j := 1) (n := 1) rfl ⊤ ⟨coord K i, coord_mem K i⟩
  have eq (i : Fin 2) : L.obj.nonvanishingLocus (s i) = Proj.basicOpen A (coord K i) :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (fun j : ULift.{u} (Fin 2) ↦ coord K j.down) (fun j ↦ coord_mem K j.down)
      (by simpa only [iSup_ulift] using iSup_basicOpen_coord_eq_top K) 1
      ⟨coord K i, coord_mem K i⟩
  let P := (InvertibleSheaf.pullback e).obj L
  have loc (i : Fin 2) : P.obj.nonvanishingLocus (e.pullbackSections L.obj ⊤ (s i)) =
      e ⁻¹ᵁ Proj.basicOpen A (coord K i) := by
    have aff : IsAffineOpen (L.obj.nonvanishingLocus (s i)) := by
      rw [eq]
      exact isAffineOpen_basicOpen_coord K i
    exact (Ample.locus e L.obj (s i) aff).trans (congrArg _ (eq i))
  refine ⟨e.pullbackSections L.obj ⊤ (s 0), e.pullbackSections L.obj ⊤ (s 1), fun x ↦ ?_⟩
  erw [loc 0, loc 1]
  have top : e x ∈ (⊤ : (projectiveLine K).Opens) := trivial
  rw [← basicOpen_coord_sup_eq_top K] at top
  exact top

theorem HasPair.congr {P Q : InvertibleSheaf X} (pair : HasPair P) (eq : mk P = mk Q) :
    HasPair Q := by
  obtain ⟨e⟩ := mk_eq_mk_iff.mp eq
  obtain ⟨a, b, cover⟩ := pair
  refine ⟨e.hom.app ⊤ a, e.hom.app ⊤ b, fun x ↦ ?_⟩
  rw [nonvanishingLocus_hom_app, nonvanishingLocus_hom_app]
  exact cover x

theorem conormal_pair (I : X.IdealSheafData) (first : I.IsExceptionalCurveOfFirstKind) :
    HasPair ((InvertibleSheaf.pullback I.subschemeι).obj
      first.isEffectiveCartier.toInvertibleSheaf) := by
  obtain ⟨K, field, e, ⟨iso⟩⟩ := first.exists_iso
  apply (coordinate_pair K e.inv).congr
  have eq : mk ((InvertibleSheaf.pullback (e.hom ≫ I.subschemeι)).obj
      first.isEffectiveCartier.toInvertibleSheaf) = mk (twistingOne K) :=
    mk_eq_mk_iff.mpr ⟨iso⟩
  rw [← LineBundleClass.pullback_mk, ← eq, ← LineBundleClass.pullback_mk,
    pullback_comp, Iso.inv_hom_id_assoc, LineBundleClass.pullback_mk]

variable (I : X.IdealSheafData) (M : InvertibleSheaf X)

/-- A section generating the quotient at y lifts to a section generating at its image. -/
theorem lift_locus (P : InvertibleSheaf I.subscheme)
    (φ : M.obj ⟶ (pushforward I.subschemeι).obj P.obj) (s : Γ(M.obj, ⊤))
    (y : I.subscheme) (hy : y ∈ P.obj.nonvanishingLocus
      (show Γ(P.obj, ⊤) from φ.app ⊤ s)) :
    I.subschemeι y ∈ M.obj.nonvanishingLocus s := by
  let g := I.subschemeι
  obtain ⟨U, t, hx⟩ := exists_mem_trivialization M.obj (g y)
  let i : U ⟶ ⊤ := homOfLE le_top
  have gen := (nonvanishingLocus_trivializationGenerator t).ge
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus gen (M.obj.presheaf.map i.op s)
  let j : g ⁻¹ᵁ U ⟶ ⊤ := homOfLE le_top
  let z : Γ(P.obj, ⊤) := φ.app ⊤ s
  let w : Γ(P.obj, g ⁻¹ᵁ U) := φ.app U (M.obj.trivializationGenerator t)
  have eq : P.obj.presheaf.map j.op z = g.app U r • w := by
    have he := (PresheafOfModules.naturality_apply φ.val i.op s).symm
    change ((pushforward g).obj P.obj).presheaf.map i.op (φ.app ⊤ s) =
      φ.app U (M.obj.presheaf.map i.op s) at he
    rw [← hr, Hom.app_smul] at he
    exact he
  have mem : y ∈ P.obj.nonvanishingLocus (P.obj.presheaf.map j.op z) := by
    rw [nonvanishingLocus_map]
    exact ⟨hx, hy⟩
  rw [eq, nonvanishingLocus_smul] at mem
  have basic : y ∈ I.subscheme.basicOpen (g.app U r) := mem.1
  rw [← Scheme.preimage_basicOpen, basicOpen_eq_inf_nonvanishingLocus i s gen hr] at basic
  exact basic.2

theorem lift_pair (pair : HasPair ((InvertibleSheaf.pullback I.subschemeι).obj M))
    (sur : Function.Surjective (Scheme.Modules.Hom.app
      ((ρ_ M.obj).inv ≫ M.obj ◁ I.toPushforwardSubscheme) ⊤)) :
    ∃ a b : Γ(M.obj, ⊤), (I.support : Set X) ⊆
      (M.obj.nonvanishingLocus a ⊔ M.obj.nonvanishingLocus b : X.Opens) := by
  let P := (InvertibleSheaf.pullback I.subschemeι).obj M
  have iso : Nonempty (M.obj ⊗ I.pushforwardSubscheme ≅
      (pushforward I.subschemeι).obj P.obj) := by
    let E := (InvertibleSheaf.toFixedRankOne X).obj M
    have hE : E.obj.obj = M.obj := by
      rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
    rw [← hE]
    refine ⟨I.tensorPushforwardSubschemeIso E.obj ≪≫ (pushforward I.subschemeι).mapIso ?_⟩
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, hE, ← InvertibleSheaf.pullback_obj_obj]
  obtain ⟨e⟩ := iso
  let φ := ((ρ_ M.obj).inv ≫ M.obj ◁ I.toPushforwardSubscheme) ≫ e.hom
  have onto : Function.Surjective (φ.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).2.comp sur
  obtain ⟨a, b, cov⟩ := pair
  obtain ⟨u, hu⟩ := onto a
  obtain ⟨v, hv⟩ := onto b
  refine ⟨u, v, ?_⟩
  rw [← I.range_subschemeι]
  rintro _ ⟨y, rfl⟩
  rcases cov y with h | h
  · exact Or.inl (lift_locus I M P φ u y (hu.symm ▸ h))
  · exact Or.inr (lift_locus I M P φ v y (hv.symm ▸ h))

end Surfaces.Red.LinearSystem
