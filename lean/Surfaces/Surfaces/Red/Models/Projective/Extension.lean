/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Projective.Supporting
public import Surfaces.Red.Duality.Step

/-! # Extending sections across a curve of the first kind -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {i : CodimensionOnePoint X}
  (first : (prime i).IsExceptionalCurveOfFirstKind)

include first

/-- If H¹ vanishes before adding E and the resulting restriction has
nonnegative degree, sections lift and H¹ still vanishes. -/
theorem extend_step {D : SchemeWeilDivisor X} {n : ℕ} (deg : row h i D = n * weight k i)
    (van : h.middle (D - Finsupp.single i 1) = 0)
    (L : InvertibleSheaf X) (eq : LineBundleClass.mk L = h.line D) :
    h.middle D = 0 ∧ Function.Surjective (Scheme.Modules.Hom.app
      ((ρ_ L.obj).inv ≫ L.obj ◁ (prime i).toPushforwardSubscheme) ⊤) := by
  let _ := curveOver k i
  have := h.prime_curve i
  let I := prime i
  let P := (InvertibleSheaf.pullback I.subschemeι).obj L
  let N := L.tensorProduct (h.cartier i).toInvertibleSheaf
  have rep : LineBundleClass.mk N = h.line (D - Finsupp.single i 1) := by
    have e := h.line_add (D - Finsupp.single i 1) (Finsupp.single i 1)
    rw [sub_add_cancel, h.line_prime] at e
    rw [mk_tensorProduct, eq, e, inv_mul_cancel_right]
  let e : N.obj ≅ L.obj ⊗ I.sheaf :=
    L.tensorProductObjIso (h.cartier i).toInvertibleSheaf ≪≫
      whiskerLeftIso L.obj (eqToIso (h.cartier i).toInvertibleSheaf_obj)
  have := h.coherent_finite N.obj 1
  have : Subsingleton (Cohomology N.obj 1) := by
    rw [h.middle_eq N rep, Int.natCast_eq_zero] at van
    exact Module.finrank_zero_iff.mp van
  have sub : Subsingleton (Cohomology (L.obj ⊗ I.sheaf) 1) :=
    (cohomologyBaseLinearEquivOfIso k e 1).surjective.subsingleton
  refine ⟨?_, I.surjective_tensorRestriction_of_subsingleton_cohomology_one L.obj sub⟩
  rw [row, h.pairing_eq_degree, ← eq, intersectionNumber_def, pullback_mk, eulerDegree_mk] at deg
  have := (h.exceptional_restriction first P n deg).1
  let E := (InvertibleSheaf.toFixedRankOne X).obj L
  have hE : E.obj.obj = L.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  have rest : Subsingleton (Cohomology (L.obj ⊗ I.pushforwardSubscheme) 1) := by
    rw [← hE]
    have : Subsingleton (Cohomology ((pushforward I.subschemeι).obj
        ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E.obj).obj) 1) := by
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj, hE, ← InvertibleSheaf.pullback_obj_obj]
      exact (I.subschemeι.cohomologyPushforwardBaseLinearEquiv k P.obj 1).injective.subsingleton
    exact (cohomologyBaseLinearEquivOfIso k (I.tensorPushforwardSubschemeIso E.obj) 1).injective
      |>.subsingleton
  let u : L.obj ⊗ SheafOfModules.unit X.ringCatSheaf ≅ L.obj :=
    eqToIso (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm) ≪≫ ρ_ L.obj
  have : Subsingleton (Cohomology (L.obj ⊗ SheafOfModules.unit X.ringCatSheaf) 1) :=
    subsingleton_cohomology_X₂ (I.shortExact_tensor_toPushforwardSubscheme L.obj) 1 sub rest
  have : Subsingleton (Cohomology L.obj 1) :=
    (cohomologyBaseLinearEquivOfIso k u 1).surjective.subsingleton
  rw [h.middle_eq L eq, Module.finrank_zero_of_subsingleton, Nat.cast_zero]

/-- Starting with H satisfying H¹(H) = 0, extend sections through all d additions
of E up to the supporting divisor H + dE, including the degree-zero step. -/
theorem extend_sections {H : SchemeWeilDivisor X} {d : ℕ}
    (deg : row h i H = d * weight k i) (van : h.middle H = 0)
    (j : ℕ) (le : j ≤ d) :
    let D := H + j • Finsupp.single i (1 : ℤ)
    h.middle D = 0 ∧ (0 < j → ∀ L : InvertibleSheaf X, LineBundleClass.mk L = h.line D →
      Function.Surjective (Scheme.Modules.Hom.app
        ((ρ_ L.obj).inv ≫ L.obj ◁ (prime i).toPushforwardSubscheme) ⊤)) := by
  induction j with
  | zero => exact ⟨by simpa using van, fun pos ↦ (lt_irrefl 0 pos).elim⟩
  | succ j ih =>
    let D := H + (j + 1) • Finsupp.single i (1 : ℤ)
    have prev : h.middle (D - Finsupp.single i 1) = 0 := by
      unfold D
      rw [succ_nsmul, ← add_assoc, add_sub_cancel_right]
      exact (ih (by omega)).1
    have eq : row h i D = ((d - (j + 1) : ℕ) : ℤ) * weight k i := by
      rw [show D = _ from rfl, map_add, deg, map_nsmul, nsmul_eq_mul,
        row, pairing_single, one_mul, one_mul, exceptional_self h i first,
        Nat.cast_sub le, sub_mul, mul_neg, sub_eq_add_neg]
    obtain ⟨L, rep⟩ := mk_surjective (h.line D)
    exact ⟨(h.extend_step first eq prev L rep).1,
      fun _ M hm ↦ (h.extend_step first eq prev M hm).2⟩

/-- For a multiple of the supporting divisor with H¹(mH) = 0, one can lift
sections both on E and to first order along E (j = 0 and j = 1). The same
statement holds up to order md - 1. -/
theorem supporting_sections {H : SchemeWeilDivisor X} {d m : ℕ}
    (zero : row h i (H + d • Finsupp.single i 1) = 0)
    (van : h.middle (m • H) = 0) (j : ℕ) (lt : j < m * d)
    (L : InvertibleSheaf X)
    (rep : LineBundleClass.mk L =
      h.line (m • (H + d • Finsupp.single i 1) - j • Finsupp.single i 1)) :
    let _ := curveOver k i
    let P := (InvertibleSheaf.pullback (prime i).subschemeι).obj L
    Function.Surjective (Scheme.Modules.Hom.app
      ((ρ_ L.obj).inv ≫ L.obj ◁ (prime i).toPushforwardSubscheme) ⊤) ∧
    (Module.finrank k (Cohomology P.obj 0) : ℤ) = (j + 1 : ℤ) * weight k i ∧
    (j = 0 → LineBundleClass.mk P = 1) := by
  let _ := curveOver k i
  let P := (InvertibleSheaf.pullback (prime i).subschemeι).obj L
  have degree : P.eulerDegree k = j * weight k i := by
    have eq := h.pairing_eq_degree i (m • (H + d • Finsupp.single i 1) - j • Finsupp.single i 1)
    dsimp only at eq
    rw [← rep, intersectionNumber_def, pullback_mk, eulerDegree_mk] at eq
    unfold row at zero
    rw [← eq, map_sub, map_nsmul, zero, smul_zero, map_nsmul, pairing_single, one_mul, one_mul,
      exceptional_self h i first, nsmul_eq_mul, mul_neg, sub_neg_eq_add, zero_add]
  refine ⟨?_, (h.exceptional_restriction first P j degree).2⟩
  have deg : row h i (m • H) = ((m * d : ℕ) : ℤ) * weight k i := by
    rw [map_add, map_nsmul, nsmul_eq_mul, row, pairing_single, one_mul, one_mul,
      exceptional_self h i first, mul_neg, ← sub_eq_add_neg, sub_eq_zero] at zero
    rw [row, map_nsmul, nsmul_eq_mul, zero, Nat.cast_mul, mul_assoc]
  rw [smul_add, smul_smul, add_sub_assoc, ← Nat.sub_add_cancel lt.le, add_smul,
    add_sub_cancel_right] at rep
  exact (h.extend_sections first deg van (m * d - j) (Nat.sub_le _ _)).2
    (Nat.sub_pos_of_lt lt) L rep

end Surfaces.Red.RegularSurface
