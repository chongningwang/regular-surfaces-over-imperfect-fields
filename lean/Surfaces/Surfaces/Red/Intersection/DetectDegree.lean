/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Ample
public import Surfaces.Red.Intersection.PrimeSupport

/-! # Detecting a nonzero degree on a dominating integral curve -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.Curve

universe u

variable {X C T : Scheme.{u}} {k K : Type u} [Field k] [Field K]

theorem generic_outside [IsIntegral C] {I : C.IdealSheafData} (eff : I.IsEffectiveCartier) :
    genericPoint C ∉ I.support := by
  intro mem
  have top : I.support = ⊤ := top_unique fun x _ ↦
    (genericPoint_specializes x).mem_closed I.support.isClosed mem
  have bot := Scheme.IdealSheafData.support_eq_top_iff.mp top
  obtain ⟨U, hu, a, reg, eq⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp eff
    (genericPoint C)
  have : Nonempty U.val := ⟨⟨_, hu⟩⟩
  rw [bot, Scheme.IdealSheafData.ideal_bot] at eq
  have ha : a = 0 := Ideal.span_singleton_eq_bot.mp eq.symm
  apply (zero_ne_one : (0 : Γ(C, U)) ≠ 1)
  apply reg
  simp [ha]

variable [C.Over (Spec (.of k))] [C.IsCurveOver k]
  [T.Over (Spec (.of K))] [T.IsCurveOver K] (j : C ⟶ X)
  (g : T ⟶ C) [IsAffineHom g] (dom : g (genericPoint T) = genericPoint C)

include dom in
/-- A positive degree on C stays positive on a dominating integral curve
over a possibly larger field. Subtract a fixed ample class before taking
a section of a high power. -/
theorem positive_over {A : LineBundleClass X} (amp : A.IsAmple) [IsAffineHom j]
    {L : LineBundleClass X} (pos : 0 < intersectionNumber k j L) :
    0 < intersectionNumber K (g ≫ j) L := by
  have cdim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k
  have tdim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := T) K
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr cdim.le
  have : RelativeDimensionLE 1 (T ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr tdim.le
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k (X := C) cdim.le
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one K (X := T) tdim.le
  obtain ⟨n, hn⟩ := exists_nat_gt (intersectionNumber k j A -
    Scheme.Modules.eulerCharBelow k C (InvertibleSheaf.trivial C).obj 2)
  obtain ⟨M, eq⟩ := mk_surjective (pullback j (L ^ n * A⁻¹))
  have deg : M.eulerDegree k = (n : ℤ) * intersectionNumber k j L - intersectionNumber k j A := by
    rw [← eulerDegree_mk, eq, ← intersectionNumber_def, intersectionNumber_mul_of_isIntegral,
      intersectionNumber_pow_of_isIntegral, intersectionNumber_inv_of_isIntegral, sub_eq_add_neg]
  have lower := le_mul_of_one_le_right (Int.natCast_nonneg n)
    (show 1 ≤ intersectionNumber k j L from pos)
  rw [InvertibleSheaf.eulerDegree_def k M, Scheme.Modules.eulerCharBelow_two] at deg
  have high : 0 < Module.finrank k (Cohomology M.obj 0) := by omega
  rw [finrank_cohomology_zero_eq_finrank_globalSections] at high
  have : Nontrivial Γ(M.obj, ⊤) := Module.nontrivial_of_finrank_pos high
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ(M.obj, ⊤))
  obtain ⟨I, eff, rep⟩ := M.exists_isEffectiveCartier_of_ne_zero s hs
  have good := eff.comap_of_isIntegral g (by rw [dom]; exact generic_outside eff)
  have nn := intersectionNumber_inv_mk_toInvertibleSheaf_nonneg K g eff good
  rw [rep, inv_inv, eq, intersectionNumber_pullback, intersectionNumber_mul_of_isIntegral,
    intersectionNumber_pow_of_isIntegral, intersectionNumber_inv_of_isIntegral] at nn
  have gt := Ample.positive (g ≫ j) K amp
  exact pos_of_mul_pos_right (by omega) (Int.natCast_nonneg n)

end Surfaces.Red.Curve
