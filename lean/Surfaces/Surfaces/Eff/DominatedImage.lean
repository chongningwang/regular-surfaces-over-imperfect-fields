/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AbelianImage
public import Surfaces.Eff.RationalCurves
public import Surfaces.Eff.ParaCurve

/-! # A para-abelian image over the algebraic closure
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {C D P Z : Scheme.{u}} {π : P ⟶ Spec (.of k)}
  {γ : C ⟶ Spec (.of k)} {δ : D ⟶ Spec (.of k)}

theorem ParaAbelian.group [IsAlgClosed k] (pa : ParaAbelian k π) :
    Nonempty (GrpObj (Over.mk π)) := by
  obtain ⟨A, e, he⟩ := pa.abelian
  exact ⟨GrpObj.ofIso (Over.isoMk (f := A.toOver) (g := Over.mk π) e he)⟩

theorem ParaAbelian.geom (pa : ParaAbelian k π) : GeometricallyIntegral π := by
  constructor
  intro K _ v Y s t sq
  exact (pa.baseChange sq).integral

theorem image_factor (i : D ⟶ P) [IsClosedImmersion i] (a : Z ⟶ D)
    [IsSchemeTheoreticallyDominant a] (v : Z ⟶ C) [Surjective v] [IsReduced C]
    (b : C ⟶ P) (eq : v ≫ b = a ≫ i) :
    ∃ d : C ⟶ D, d ≫ i = b ∧ IsSchemeTheoreticallyDominant d := by
  have := IsSchemeTheoreticallyDominant.of_isDominant v
  have le : i.ker ≤ b.ker := by
    rw [← v.ker_comp_of_isSchemeTheoreticallyDominant, eq,
      a.ker_comp_of_isSchemeTheoreticallyDominant]
  let d := IsClosedImmersion.lift i b le
  have fac : d ≫ i = b := IsClosedImmersion.lift_fac ..
  have : IsSchemeTheoreticallyDominant (v ≫ d) := by
    have w : v ≫ d = a := (cancel_mono i).mp (by rw [Category.assoc, fac, eq])
    rw [w]
    infer_instance
  exact ⟨d, fac, IsSchemeTheoreticallyDominant.of_comp v d⟩

theorem dominated_image [IsAlgClosed k] (pa : ParaAbelian k π) (pc : ParaAbelian k γ)
    (i : D ⟶ P) [IsClosedImmersion i] (hi : i ≫ π = δ)
    (a : Z ⟶ D) [IsSchemeTheoreticallyDominant a] (v : Z ⟶ C) [Surjective v]
    (b : C ⟶ P) (hb : b ≫ π = γ) (eq : v ≫ b = a ≫ i) :
    Nonempty (GrpObj (Over.mk δ)) ∧ GeometricallyIntegral δ := by
  have := pc.integral
  obtain ⟨d, fac, dense⟩ := image_factor i a v b eq
  have hd : d ≫ δ = γ := by rw [← hi, ← Category.assoc, fac, hb]
  have := pa.1
  have := pc.1
  have : IsProper δ := hi ▸ inferInstanceAs (IsProper (i ≫ π))
  have : IsProper (d ≫ δ) := hd.symm ▸ pc.1
  have := IsProper.of_comp d δ
  have : GeometricallyIntegral (d ≫ δ) := hd.symm ▸ pc.geom
  obtain ⟨gc⟩ := pc.group
  obtain ⟨gp⟩ := pa.group
  let f : Over.mk γ ⟶ Over.mk δ := Over.homMk d hd
  let j : Over.mk δ ⟶ Over.mk π := Over.homMk i hi
  have : IsProper (Over.mk γ).hom := pc.1
  have : GeometricallyIntegral (Over.mk γ).hom := pc.geom
  have : IsProper (Over.mk π).hom := pa.1
  have : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion i)
  have : IsSchemeTheoreticallyDominant f.left := dense
  have : QuasiCompact f.left := inferInstanceAs (QuasiCompact d)
  exact ⟨image_group f j, geometric_image d inferInstance⟩

end Surfaces.Eff
