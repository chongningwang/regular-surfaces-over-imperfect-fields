/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Pencil
public import Surfaces.Red.Intersection.Modification

/-! # A moving multiple of a nonempty effective divisor on a curve -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.CurveAmple

universe u


open LinearSystem
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]

include k in
/-- Minimize the first cohomology dimension over all nonnegative multiples. -/
theorem moving (I : X.IdealSheafData) (eff : I.IsEffectiveCartier)
    (fin : (I.support : Set X).Finite) :
    ∃ (n : ℕ) (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)),
      mk L = (mk eff.toInvertibleSheaf)⁻¹ ^ (n + 1) ∧
        (I.support : Set X) ⊆ L.obj.nonvanishingLocus s := by
  classical
  let M := eff.toInvertibleSheaf
  let d (P : InvertibleSheaf X) := Module.finrank k (Cohomology P.obj 1)
  let p (m : ℕ) := ∃ (n : ℕ) (P : InvertibleSheaf X), mk P = (mk M)⁻¹ ^ n ∧ d P = m
  have existsP : ∃ m, p m := ⟨_, 0, InvertibleSheaf.trivial X, by rw [pow_zero, mk_trivial], rfl⟩
  obtain ⟨n, P, rep, val⟩ := Nat.find_spec existsP
  obtain ⟨L, eq⟩ := mk_surjective ((mk M)⁻¹ ^ (n + 1))
  let N := L.tensorProduct M
  have same : mk N = mk P := by
    rw [show N = L.tensorProduct M from rfl, mk_tensorProduct, eq, pow_succ, inv_mul_cancel_right,
      rep]
  have low : d N ≤ d L := by
    obtain ⟨e⟩ := mk_eq_mk_iff.mp same
    rw [show d N = d P from (cohomologyBaseLinearEquivOfIso k e 1).finrank_eq, val]
    exact Nat.find_min' existsP ⟨n + 1, L, eq, rfl⟩
  have : IsFinite (I.subscheme ↘ Spec (.of k)) :=
    I.isFinite_subschemeι_comp_of_finite_support k fin
  have := isAffine_of_isAffineHom (I.subscheme ↘ Spec (.of k))
  have triv := mk_eq_one_iff.mpr (Modification.trivial_on_finite k
    ((InvertibleSheaf.pullback I.subschemeι).obj L))
  refine ⟨n, L, ?_⟩
  suffices Function.Surjective (Scheme.Modules.Hom.app
      ((ρ_ L.obj).inv ≫ L.obj ◁ I.toPushforwardSubscheme) ⊤) by
    obtain ⟨s, mem⟩ := lifting_section I L triv this
    exact ⟨s, eq, mem⟩
  have dim := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).mpr dim
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k dim 0
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k dim 1
  let a : N.obj ≅ L.obj ⊗ I.sheaf :=
    L.tensorProductObjIso M ≪≫ whiskerLeftIso L.obj (eqToIso eff.toInvertibleSheaf_obj)
  let b : L.obj ⊗ SheafOfModules.unit X.ringCatSheaf ≅ L.obj :=
    eqToIso (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm) ≪≫ ρ_ L.obj
  have fa := (finiteDimensional_cohomology_congr k a 1).mp
    (N.finiteDimensional_cohomology_of_isIntegral k (by decide : 1 < 2))
  have fb := (finiteDimensional_cohomology_congr k b 1).mpr
    (L.finiteDimensional_cohomology_of_isIntegral k (by decide : 1 < 2))
  have sub : Subsingleton (Cohomology (L.obj ⊗ I.pushforwardSubscheme) 1) := by
    obtain ⟨e⟩ := quotient_iso I L triv
    have := subsingleton_cohomology_succ_of_isAffine (𝟙_ I.subscheme.Modules) 0
    have : Subsingleton (Cohomology I.pushforwardSubscheme 1) :=
      (I.subschemeι.cohomologyPushforwardBaseLinearEquiv k (𝟙_ I.subscheme.Modules) 1).injective
        |>.subsingleton
    exact (cohomologyBaseLinearEquivOfIso k e 1).injective.subsingleton
  have le : Module.finrank k (Cohomology (L.obj ⊗ I.sheaf) 1) ≤
      Module.finrank k (Cohomology (L.obj ⊗ SheafOfModules.unit X.ringCatSheaf) 1) := by
    rw [← (cohomologyBaseLinearEquivOfIso k a 1).finrank_eq,
      (cohomologyBaseLinearEquivOfIso k b 1).finrank_eq]
    exact low
  exact (sections_surjective_of_min (I.shortExact_tensor_toPushforwardSubscheme L.obj)
    fa fb sub le).comp (ConcreteCategory.bijective_of_isIso ((ρ_ L.obj).inv.app ⊤)).2

end Surfaces.Eff.CurveAmple
