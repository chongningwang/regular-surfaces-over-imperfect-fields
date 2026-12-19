/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveCompact

/-! # Constancy on an affine line in a geometric fiber

Completing the source gives a map on the projective line. This proves
equality of the induced morphisms, including the field maps on residue
fields.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits Polynomial

variable {k F : Type u} [Field k] [Field F] {P : Scheme.{u}} {π : P ⟶ Spec (.of k)}

theorem ParaAbelian.projective_line [IsAlgClosed k] (h : ParaAbelian k π)
    {g : projectiveLine k ⟶ P} (w : g ≫ π = projectiveLine k ↘ Spec (.of k)) :
    ∃ c : Spec (.of k) ⟶ P, g = (projectiveLine k ↘ Spec (.of k)) ≫ c := by
  obtain ⟨A, e, he⟩ := h.abelian
  let f : projectiveLine.toOver k ⟶ A.toOver :=
    Over.homMk (g ≫ e.inv) (by rw [← he, Category.assoc, e.inv_hom_id_assoc, w]; rfl)
  obtain ⟨c, hc, -⟩ := projectiveLine.existsUnique_constant A f
  refine ⟨c.left ≫ e.hom, ?_⟩
  have h' : g ≫ e.inv = (projectiveLine k ↘ Spec (.of k)) ≫ c.left :=
    congrArg (·.left) hc
  rw [← Category.assoc, ← h', Category.assoc, e.inv_hom_id, Category.comp_id]

theorem ParaAbelian.affine_line [IsAlgClosed F] (h : ParaAbelian k π)
    (v : Spec (.of F) ⟶ Spec (.of k)) {g : Spec (.of F[X]) ⟶ P}
    (w : g ≫ π = Spec.map (CommRingCat.ofHom (algebraMap F F[X])) ≫ v) :
    ∃ c : Spec (.of F) ⟶ P, g = Spec.map (CommRingCat.ofHom (algebraMap F F[X])) ≫ c := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap F F[X]))
  let j := projectiveLine.polynomialChartι F 0
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := Scheme.IsCurveOver.isNoetherian F (projectiveLine F)
  have : TauCeti.AlgebraicGeometry.IsRegular (projectiveLine F) := ⟨fun _ ↦ inferInstance⟩
  let sq := IsPullback.of_hasPullback π v
  let b := sq.lift g p w
  have pa := h.baseChange sq
  have := pa.1
  obtain ⟨a, ha, ja⟩ := extend_curve j b
    ((sq.lift_snd ..).trans (projectiveLine.polynomialChartι_over F 0).symm)
  obtain ⟨c, rfl⟩ := pa.projective_line ha
  refine ⟨c ≫ pullback.fst π v, ?_⟩
  have e : b ≫ pullback.fst π v = g := sq.lift_fst ..
  rw [← e, ← ja, ← Category.assoc j, projectiveLine.polynomialChartι_over, Category.assoc]

theorem ParaAbelian.endpoints [IsAlgClosed F] (h : ParaAbelian k π)
    (v : Spec (.of F) ⟶ Spec (.of k)) {g : Spec (.of F[X]) ⟶ P}
    (w : g ≫ π = Spec.map (CommRingCat.ofHom (algebraMap F F[X])) ≫ v) (s t : F) :
    Spec.map (CommRingCat.ofHom (evalRingHom s)) ≫ g =
      Spec.map (CommRingCat.ofHom (evalRingHom t)) ≫ g := by
  obtain ⟨c, rfl⟩ := h.affine_line v w
  have id (u : F) : CommRingCat.ofHom (algebraMap F F[X]) ≫
      CommRingCat.ofHom (evalRingHom u) = 𝟙 (CommRingCat.of F) :=
    CommRingCat.hom_ext (RingHom.ext fun x ↦ by simp [algebraMap_eq])
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, id, id]

end Surfaces.Eff
