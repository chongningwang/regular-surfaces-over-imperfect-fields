/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Pencil
public import Surfaces.Red.Models.Local.ChartBasic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus

/-! # Keeping the open set of a section in Cartier descent

A nowhere dense zero scheme on an integral scheme determines the inverse
line class as well as the nonvanishing open. We use the evaluation of a
section against a local section of the dual.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules MonoidalCategory LinearSystem

namespace FieldLimit

variable {X : Scheme.{u}} {F L : InvertibleSheaf X}

set_option backward.isDefEq.respectTransparency false in
theorem section_map (s : Γ(L.obj, ⊤)) (eq : mk F * mk L = 1) :
    ∃ φ : F.obj ⟶ 𝟙_ X.Modules, ∀ (U : X.Opens) (t : Γ(F.obj, U)),
      X.basicOpen (show Γ(X, U) from φ.app U t) =
        F.obj.nonvanishingLocus t ⊓ L.obj.nonvanishingLocus s := by
  obtain ⟨iso⟩ := mk_eq_one_iff.mp ((mk_tensorProduct F L).trans eq)
  let e : F.obj ⊗ L.obj ≅ 𝟙_ X.Modules := (F.tensorProductObjIso L).symm ≪≫ iso
  let f : 𝟙_ X.Modules ⟶ L.obj := L.obj.unitHomEquivTop.symm s
  have fe : f.app ⊤ (1 : Γ(X, ⊤)) = s := by
    have h := L.obj.unitHomEquivTop.apply_symm_apply s
    rw [unitHomEquivTop_apply] at h
    exact h
  refine ⟨(ρ_ F.obj).inv ≫ F.obj ◁ f ≫ e.hom, fun U t ↦ ?_⟩
  have res : f.app U (1 : Γ(X, U)) = L.obj.presheaf.map U.leTop.op s := by
    have nat := PresheafOfModules.naturality_apply f.val U.leTop.op
      (1 : Γ(X, ⊤))
    rw [← fe]
    have one : (𝟙_ X.Modules).presheaf.map U.leTop.op (1 : Γ(X, ⊤)) = (1 : Γ(X, U)) :=
      map_one (X.presheaf.map U.leTop.op).hom
    exact (congrArg (f.app U) one.symm).trans nat
  let _ := LinearSystem.inv_product F L
  rw [← nonvanishingLocus_unit, Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, rightUnitor_inv_app_eq_tmulRight, whiskerLeft_app_tmulRight]
  rw [res]
  refine (nonvanishingLocus_hom_app e (tmulRight F.obj
    (L.obj.presheaf.map U.leTop.op s) t)).trans ?_
  rw [tensor_locus, nonvanishingLocus_map, ← inf_assoc,
    inf_eq_left.mpr (F.obj.nonvanishingLocus_le t)]

theorem ideal_of_section [IsIntegral X] {s : Γ(L.obj, ⊤)}
    (ne : (L.obj.nonvanishingLocus s : Set X).Nonempty) :
    ∃ (I : X.IdealSheafData) (eff : I.IsEffectiveCartier),
      mk eff.toInvertibleSheaf = (mk L)⁻¹ ∧ outside I = L.obj.nonvanishingLocus s := by
  let F := InvertibleSheaf.dual L
  have rep : mk F = (mk L)⁻¹ := (inv_mk L).symm
  obtain ⟨φ, form⟩ := section_map (F := F) s (by rw [rep, inv_mul_cancel])
  let I := φ.imageIdealSheaf
  have loc : outside I = L.obj.nonvanishingLocus s := by
    ext x
    obtain ⟨U, hu, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    change x ∉ I.support ↔ _
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hu⟩) hx,
      Scheme.mem_zeroLocus_iff, Hom.imageIdealSheaf_ideal]
    constructor
    · intro out
      by_contra bad
      apply out
      intro r hr
      obtain ⟨t, rfl⟩ := (Hom.mem_imageIdeal φ).mp hr
      rw [form]
      exact fun h ↦ bad h.2
    · intro h inside
      obtain ⟨t, ht⟩ := exists_mem_nonvanishingLocus_of_isAffineOpen F.obj hu hx
      exact inside _ ((Hom.mem_imageIdeal φ).mpr ⟨t, rfl⟩) (by rw [form]; exact ⟨ht, h⟩)
  have nz : φ ≠ 0 := by
    obtain ⟨x, hx⟩ := ne
    intro zero
    obtain ⟨U, hu, hU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    obtain ⟨t, ht⟩ := exists_mem_nonvanishingLocus_of_isAffineOpen F.obj hu hU
    have mem : x ∈ X.basicOpen (show Γ(X, U) from φ.app U t) :=
      (form U t).symm ▸ (show x ∈ _ ⊓ _ from ⟨ht, hx⟩)
    rw [zero, Hom.zero_app] at mem
    change x ∈ X.basicOpen (0 : Γ(X, U)) at mem
    rw [Scheme.basicOpen_zero] at mem
    exact mem
  have := F.mono_of_ne_zero_to_unit φ nz
  exact ⟨I, F.isEffectiveCartier_imageIdealSheaf φ,
    (F.mk_toInvertibleSheaf_imageIdealSheaf φ).trans rep, loc⟩

end FieldLimit

end Surfaces.Eff
