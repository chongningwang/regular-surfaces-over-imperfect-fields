/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ParameterSurface
public import Surfaces.Eff.ParameterShift

/-! # Extension of the generic-curve action on a regular surface

Apply minimality once over the function field of the parameter group.
Spreading and descent then extend the action over the original field.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Family

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {E C : Over (Spec (.of k))} [GrpObj E] [Smooth E.hom]
  [IsIntegral C.left] {ω : InvertibleSheaf X} {n : ℕ}
  (h : RegularSurface k X) (can : IsCanonical k X ω) (pos : 0 < n) (tor : mk ω ^ n = 1)
  (i : C ⟶ X.asOver (Spec (.of k))) [IsPreimmersion i.left] [Flat i.left] [IsDominant i.left]

include h can pos tor

theorem extend_parameter [Algebra k K] (min : MinimalMaps K) (bc : CanonicalBaseChange k K)
    (b : Over.mk (Spec.algebraMap k K) ⟶ E) [IsPreimmersion b.left] [Flat b.left]
    (d : PointAction E C) :
    ∃ f : Over.mk (Spec.algebraMap k K) ⊗ X.asOver (Spec (.of k)) ⟶ X.asOver (Spec (.of k)),
      Agrees d i b f := by
  let T := Over.mk (Spec.algebraMap k K)
  let U := X.asOver (Spec (.of k))
  let _ := Extend.over k K X
  have : IsIntegral (U ⊗ T).left := (Extend.regular_parameter b h).integral
  have : IsIntegral U.left := h.integral
  obtain ⟨_, dom⟩ := dense_product i T
  let j : (C ⊗ T).left ⟶ Extend k K X := (i ▷ T).left
  have : IsDominant j := dom
  have : IsPreimmersion j :=
    MorphismProperty.of_isPullback (right_square i T).flip inferInstance
  have : Flat j := MorphismProperty.of_isPullback (right_square i T).flip inferInstance
  let σ := (Over.forget _).mapIso (d.shiftIso b)
  have w : σ.hom ≫ (i ▷ T).left ≫ (snd U T).left = (i ▷ T).left ≫ (snd U T).left := by
    refine congrArg Over.Hom.left (show (d.shiftIso b).hom ≫ i ▷ T ≫ snd U T =
      i ▷ T ≫ snd U T from ?_)
    rw [whiskerRight_snd, d.shift_over]
  obtain ⟨q, e, overK⟩ := Extend.extend_map b min bc h can pos tor j σ w
  have base : q ≫ (U ⊗ T).hom = (U ⊗ T).hom := by
    rw [← (snd U T).w]
    change q ≫ Extend.base k K X ≫ T.hom = Extend.base k K X ≫ T.hom
    rw [← Category.assoc]
    exact congrArg (· ≫ T.hom) overK
  exact ⟨_, d.agrees_of_extension b i (u := Over.homMk q base) (Over.OverMorphism.ext e)⟩

theorem extend_translation [IsProper E.hom] [GeometricallyIrreducible E.hom]
    [IsIntegral E.left] (min : ∀ (F : Type u) [Field F] [Algebra k F], MinimalMaps F)
    (bc : ∀ (F : Type u) [Field F] [Algebra k F], CanonicalBaseChange k F)
    {a : X.asOver (Spec (.of k)) ⟶ E} {v : E ⟶ E} (d : Translation (i ≫ a) v) :
    Nonempty (Translation a v) := by
  let _ : E.left.Over (Spec (.of k)) := ⟨E.hom⟩
  let pt := genericPoint E.left
  let F := E.left.residueField pt
  let b : Over.mk (Spec.algebraMap k F) ⟶ E := Over.homMk (E.left.fromSpecResidueField pt)
    (E.left.fromSpecResidueField_comp_over k pt)
  have : IsPreimmersion b.left :=
    inferInstanceAs (IsPreimmersion (E.left.fromSpecResidueField pt))
  have : Flat b.left := flat_generic _
  have : IsIntegral (Over.mk (Spec.algebraMap k F)).left := inferInstanceAs (IsIntegral (Spec F))
  have : IsDominant b.left := isDominant_iff_genericPoint_eq.mpr
    (Scheme.fromSpecResidueField_apply pt _)
  obtain ⟨f, w⟩ := extend_parameter h can pos tor i (min F) (bc F) b d.toPointAction
  have : IsIntegral (X.asOver (Spec (.of k))).left := h.integral
  have : IsProper (X.asOver (Spec (.of k))).hom := h.proper
  exact translate b i d w

end Family

end Surfaces.Eff
