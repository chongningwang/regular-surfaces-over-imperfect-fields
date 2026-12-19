/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Separable.Surface
public import Surfaces.Red.Intersection.DetectDegree

/-! # Numerical triviality after algebraic scalar extension -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red

universe u

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}} [X.Over (Spec (.of k))]

omit [X.Over (Spec (.of k))] in
/-- On a curve dominating a curve over a smaller field, degree zero stays
zero. Apply positivity to every twist of a fixed ample class by the given
class or its inverse. -/
theorem Curve.zero_over {C T : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [T.Over (Spec (.of K))] [T.IsCurveOver K] (j : C ⟶ X) [IsAffineHom j]
    (g : T ⟶ C) [IsAffineHom g] (dom : g (genericPoint T) = genericPoint C)
    {A L : LineBundleClass X} (amp : A.IsAmple) (zero : intersectionNumber k j L = 0) :
    intersectionNumber K (g ≫ j) L = 0 := by
  have cdim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k
  have tdim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := T) K
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr cdim.le
  have : RelativeDimensionLE 1 (T ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr tdim.le
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    k (X := C) cdim.le
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    K (X := T) tdim.le
  obtain ⟨n, hn⟩ := exists_nat_gt (intersectionNumber K (g ≫ j) A)
  have nonneg (M : LineBundleClass X) (eq : intersectionNumber k j M = 0) :
      0 ≤ intersectionNumber K (g ≫ j) M := by
    have pos : 0 < intersectionNumber k j (M ^ n * A) := by
      rw [intersectionNumber_mul_of_isIntegral, intersectionNumber_pow_of_isIntegral,
        eq, mul_zero, zero_add]
      exact Ample.positive j k amp
    have up := positive_over j g dom amp pos (K := K)
    rw [intersectionNumber_mul_of_isIntegral, intersectionNumber_pow_of_isIntegral] at up
    by_contra! neg
    have := mul_le_mul_of_nonneg_left (show intersectionNumber K (g ≫ j) M ≤ -1 by omega)
      (Int.natCast_nonneg n)
    omega
  have inv := nonneg L⁻¹ (by rw [intersectionNumber_inv_of_isIntegral, zero, neg_zero])
  rw [intersectionNumber_inv_of_isIntegral] at inv
  exact le_antisymm (neg_nonneg.mp inv) (nonneg L zero)

/-- Test on an integral curve upstairs by taking its scheme-theoretic image
downstairs. An algebraic extension need not be finite. -/
theorem RegularSurface.scalar_zero (h : RegularSurface k X) (K : Type u) [Field K]
    [Algebra k K] [Algebra.IsIntegral k K] {ω : InvertibleSheaf X}
    (zero : TestDegrees k X ω (· = 0)) :
    TestDegrees K (scalarExtension k X K)
      ((InvertibleSheaf.pullback (scalarProjection k X K)).obj ω) (· = 0) := by
  rw [testDegrees_iff_intersection]
  intro T integral over i closed eq dim
  have := h.proper
  have := scalarProjection_integral K X (k := k)
  have : IsProper (T ↘ Spec (.of K)) := by
    rw [eq]
    have : IsProper (scalarExtension k X K ↘ Spec (.of K)) :=
      inferInstanceAs (IsProper (Limits.pullback.snd _ _))
    infer_instance
  have : T.IsCurveOver K := ⟨dim⟩
  rw [← pullback_mk, intersectionNumber_pullback]
  let f := i ≫ scalarProjection k X K
  have : IsIntegralHom f := inferInstanceAs (IsIntegralHom (i ≫ scalarProjection k X K))
  have : IsIntegralHom (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have := IsIntegralHom.of_comp f.toImage f.imageι
  have sur := f.toImage_surjective_of_isClosed_range f.isClosedMap.isClosed_range
  have : Surjective f.toImage := ⟨sur⟩
  have bound : topologicalKrullDim f.image ≤ 1 := by
    exact (f.toImage.isClosedMap.specializingMap.topologicalKrullDim_le_of_surjective sur).trans
      dim.le
  change intersectionNumber K f (LineBundleClass.mk ω) = 0
  rcases bound.eq_or_lt with one | small
  · let _ : f.image.Over (Spec (.of k)) := ⟨f.imageι ≫ X ↘ Spec (.of k)⟩
    have : IsProper (f.image ↘ Spec (.of k)) :=
      inferInstanceAs (IsProper (f.imageι ≫ X ↘ Spec (.of k)))
    have : f.image.IsCurveOver k := ⟨one⟩
    obtain ⟨A, amp⟩ := h.ample
    have test := (testDegrees_iff_intersection k ω _).mp zero f.image f.imageι rfl one
    exact f.toImage_imageι ▸ Curve.zero_over f.imageι f.toImage
      (isDominant_iff_genericPoint_eq.mp inferInstance) amp test (K := K)
  · have ht : topologicalKrullDim f.image = ↑(Order.height (genericPoint f.image)) := by
      rw [TauCeti.height_eq_topologicalKrullDim_closure_singleton, (genericPoint_spec _).def,
        (Homeomorph.Set.univ f.image).isHomeomorph.topologicalKrullDim_eq]
    rw [ht] at small
    have lt := WithBot.coe_lt_coe.mp (show _ < (↑(1 : ℕ∞) : WithBot ℕ∞) from small)
    rw [Order.lt_one_iff.mp lt] at ht
    have := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp ht
    exact intersectionNumber_eq_zero_of_eq_comp K f f.toImage f.imageι f.toImage_imageι.symm
      (t := genericPoint f.image) (fun _ ↦ specializes_of_eq (Subsingleton.elim _ _)) _

end Surfaces.Red
