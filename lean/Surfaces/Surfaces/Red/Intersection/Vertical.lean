/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Birational
public import Surfaces.Red.Intersection.Sections
public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-! # Vertical representatives of pullbacks from a curve -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X C : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : RegularSurface k X)

/-- Picard excision in terms of the Weil divisor map used for the surface pairing. -/
theorem supported_of_trivial (U : X.Opens) (a : LineBundleClass X)
    (triv : pullback U.ι a = 1) :
    ∃ D : SchemeWeilDivisor X, (∀ i ∈ D.support, (i : X) ∉ U) ∧ h.line D = a := by
  classical
  have := h.integral
  have := h.proper
  have := h.factorial
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have mem := (pullback_eq_one_iff_mem_closure_of_isOpenImmersion U.ι).mp triv
  refine Subgroup.closure_induction (p := fun b _ ↦
    ∃ D : SchemeWeilDivisor X, (∀ i ∈ D.support, (i : X) ∉ U) ∧ h.line D = b) ?_ ?_ ?_ ?_ mem
  · rintro _ ⟨i, out, rfl⟩
    rw [U.range_ι] at out
    refine ⟨Finsupp.single i 1, ?_, by rw [primeDivisorClass_def, h.line_prime]⟩
    intro j hj
    have eq := Finsupp.support_single_subset hj
    exact (Finset.mem_singleton.mp eq).symm ▸ out
  · exact ⟨0, by simp, h.line_zero⟩
  · rintro _ _ _ _ ⟨D, hd, rfl⟩ ⟨E, he, rfl⟩
    refine ⟨D + E, fun i hi ↦ ?_, h.line_add D E⟩
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi | hi
    · exact hd i hi
    · exact he i hi
  · rintro _ _ ⟨D, hd, rfl⟩
    refine ⟨-D, by simpa only [Finsupp.support_neg] using hd, ?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← h.line_add, neg_add_cancel, h.line_zero]

/-- Over a closed point the reduced prime factors through its one-point image. -/
theorem contracted_of_closed (g : X ⟶ C) (i : CodimensionOnePoint X)
    [IsProper ((prime i).subschemeι ≫ g)] (cl : IsClosed {g (i : X)}) : Contracted g i := by
  let f := (prime i).subschemeι ≫ g
  let x := genericPoint (prime i).subscheme
  have cl' : IsClosed {f x} := by
    simpa only [f, x, Scheme.Hom.comp_apply, prime,
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton] using cl
  refine ⟨_, f.toImage, f.imageι, f.toImage_imageι.symm, f.toImage x, fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := f.toImage_surjective_of_isClosed_range f.isClosedMap.isClosed_range y
  have eq : f z = f x := ((genericPoint_specializes z).map f.continuous).mem_closed cl' rfl
  apply specializes_of_eq
  apply f.imageι.isClosedEmbedding.injective
  simpa only [← Scheme.Hom.comp_apply, f.toImage_imageι] using eq

/-- Trivialize the line bundle around the generic point of the curve.
Excision on the surface leaves only components over closed points. -/
theorem vertical_pullback [IsIntegral C] (dim : topologicalKrullDim C ≤ 1)
    (g : X ⟶ C) [IsProper g] (L : LineBundleClass C) :
    ∃ V : SchemeWeilDivisor X, (∀ i ∈ V.support, Contracted g i) ∧ h.line V = pullback g L := by
  obtain ⟨M, rfl⟩ := mk_surjective L
  obtain ⟨U, e, hx⟩ := Scheme.Modules.exists_mem_trivialization M.obj (genericPoint C)
  have triv : pullback U.ι (LineBundleClass.mk M) = 1 := by
    rw [pullback_mk, mk_eq_one_iff]
    exact ⟨((Scheme.Modules.restrictFunctorIsoPullback _).app M.obj).symm ≪≫
      (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict e).symm⟩
  obtain ⟨V, out, rep⟩ := h.supported_of_trivial (g ⁻¹ᵁ U) (pullback g (LineBundleClass.mk M)) (by
    rw [pullback_comp, ← morphismRestrict_ι, ← pullback_comp, triv, pullback_one])
  refine ⟨V, fun i hi ↦ contracted_of_closed g i ?_, rep⟩
  apply Scheme.isClosed_singleton_of_ne_genericPoint dim
  intro eq
  exact out i hi (show g (i : X) ∈ U by rw [eq]; exact hx)

end Surfaces.Red.RegularSurface
