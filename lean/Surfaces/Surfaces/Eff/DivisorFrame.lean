/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RetractionRing
public import Surfaces.Eff.GermFrame
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk

/-! # Local equations of an effective Cartier divisor in its own ideal

An affine frame of the invertible ideal gives a generator of the
stalk ideal at every point of its domain. At the generic point of an
integral divisor this generator is a uniformizer.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.IdealSheafData Scheme.Modules Retraction

variable {S : Scheme.{u}} {I : S.IdealSheafData} (eff : I.IsEffectiveCartier)

noncomputable def idealInclusion :
    eff.toInvertibleSheaf.obj ⟶ SheafOfModules.unit S.ringCatSheaf :=
  eqToHom eff.toInvertibleSheaf_obj ≫ I.sheafι

theorem idealInclusion_range (U : S.Opens) :
    Set.range ((idealInclusion eff).app U) = (I.sections U : Set Γ(S, U)) := by
  have : IsIso (eqToHom eff.toInvertibleSheaf_obj) := inferInstance
  let f := (eqToHom eff.toInvertibleSheaf_obj).app U
  exact ((ConcreteCategory.bijective_of_isIso f).2.range_comp (I.sheafι.app U)).trans
    (I.range_sheafι_app U)

variable [IsIntegral I.subscheme]

structure DivisorFrame where
  U : S.Opens
  affine : IsAffineOpen U
  mem : I.subschemeι (genericPoint I.subscheme) ∈ U
  s : Γ(eff.toInvertibleSheaf.obj, U)
  gen : Generates eff.toInvertibleSheaf s

theorem divisor_frame (x : I.subscheme) :
    ∃ a : DivisorFrame eff, I.subschemeι x ∈ a.U := by
  obtain ⟨U, hx, aff, s, gen⟩ := affine_frame eff.toInvertibleSheaf (I.subschemeι x)
  exact ⟨⟨U, aff, ((genericPoint_specializes x).map I.subschemeι.continuous).mem_open
    U.isOpen hx, s, gen⟩, hx⟩

namespace DivisorFrame

variable {eff} (a : DivisorFrame eff)

@[expose] noncomputable def equation : Γ(S, a.U) := (idealInclusion eff).app _ a.s

@[expose] noncomputable def parameter : ring I.subschemeι :=
  S.presheaf.germ a.U _ a.mem a.equation

theorem principal : I.sections a.U = Ideal.span {a.equation} := by
  ext t
  rw [← SetLike.mem_coe, ← idealInclusion_range eff, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨b, rfl, -⟩ := a.gen.coeff s
    exact ⟨b, (Hom.app_smul (idealInclusion eff) b a.s).symm⟩
  rintro ⟨b, rfl⟩
  exact ⟨b • a.s, Hom.app_smul _ _ _⟩

theorem stalk (x : S) (hx : x ∈ a.U) :
    I.stalkIdeal x = Ideal.span {S.presheaf.germ a.U x hx a.equation} := by
  let U : S.affineOpens := ⟨a.U, a.affine⟩
  rw [I.stalkIdeal_eq_map U _ hx, ← I.sections_eq_ideal, a.principal,
    Ideal.map_span, Set.image_singleton]

theorem kernel : RingHom.ker (residue I.subschemeι) = Ideal.span {a.parameter} := by
  rw [residue, Scheme.Hom.ker_stalkMap_of_isClosedImmersion, ker_subschemeι, a.stalk _ a.mem]
  rfl

theorem zero : residue I.subschemeι a.parameter = 0 := by
  rw [← RingHom.mem_ker, a.kernel]
  exact Ideal.mem_span_singleton_self _

theorem divides (b : ring I.subschemeι) (h : residue I.subschemeι b = 0) :
    a.parameter ∣ b := by
  rw [← Ideal.mem_span_singleton, ← a.kernel]
  exact h

theorem regular (x : I.subscheme) (hx : I.subschemeι x ∈ a.U) :
    a.parameter ∈ near I.subschemeι x := by
  exact ⟨S.presheaf.germ a.U _ hx a.equation, ConcreteCategory.congr_hom
    (S.presheaf.germ_stalkSpecializes hx
      ((genericPoint_specializes x).map I.subschemeι.continuous)) a.equation⟩

theorem order [IsIntegral S] [IsLocallyNoetherian S]
    (codim : Order.coheight (I.subschemeι (genericPoint I.subscheme)) = 1) :
    S.ord (fieldMap I.subschemeι a.parameter) (I.subschemeι (genericPoint I.subscheme)) = 1 := by
  apply Scheme.ord_algebraMap_stalk_eq_one codim (specializes_refl _)
  rw [TopCat.Presheaf.stalkSpecializes_refl, ← a.kernel, IsLocalRing.ker_eq_maximalIdeal _
    (I.subschemeι.stalkMap_surjective _)]
  exact Ideal.comap_id _

end DivisorFrame

end Surfaces.Eff
