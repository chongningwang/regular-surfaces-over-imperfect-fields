/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Curve
public import Surfaces.Red.Intersection.PositiveCone

/-! # Monotonicity of first cohomology under addition of a prime divisor -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X)

def middle (D : SchemeWeilDivisor X) : ℤ :=
  Module.finrank k (Cohomology (mk_surjective (h.line D)).choose.obj 1)

theorem middle_eq {D : SchemeWeilDivisor X} (L : InvertibleSheaf X)
    (eq : LineBundleClass.mk L = h.line D) :
    h.middle D = Module.finrank k (Cohomology L.obj 1) := by
  obtain ⟨e⟩ := mk_eq_mk_iff.mp ((mk_surjective (h.line D)).choose_spec.trans eq.symm)
  exact congrArg Nat.cast (cohomologyBaseLinearEquivOfIso k e 1).finrank_eq

theorem rank_step {S : ShortComplex X.Modules} (ex : S.ShortExact)
    (a : FiniteDimensional k (Cohomology S.X₁ 1)) (b : FiniteDimensional k (Cohomology S.X₂ 1)) :
    (Subsingleton (Cohomology S.X₃ 1) →
      Module.finrank k (Cohomology S.X₂ 1) ≤ Module.finrank k (Cohomology S.X₁ 1)) ∧
    (Subsingleton (Cohomology S.X₃ 0) →
      Module.finrank k (Cohomology S.X₁ 1) ≤ Module.finrank k (Cohomology S.X₂ 1)) := by
  constructor
  · intro v
    suffices Function.Surjective (cohomologyMapBaseLinear k X S.f 1) from
      LinearMap.finrank_le_finrank_of_surjective this
    rw [coe_cohomologyMapBaseLinear]
    exact fun y ↦ (exact_cohomologyMap_cohomologyMap ex 1 y).mp (Subsingleton.elim _ _)
  · intro v
    suffices Function.Injective (cohomologyMapBaseLinear k X S.f 1) from
      LinearMap.finrank_le_finrank_of_injective this
    apply (injective_iff_map_eq_zero _).mpr
    rw [coe_cohomologyMapBaseLinear]
    intro x hx
    obtain ⟨z, rfl⟩ := (exact_cohomologyδ_cohomologyMap ex 0 1 rfl x).mp hx
    rw [Subsingleton.elim z 0, map_zero]

theorem middle_step (t : CodimensionOnePoint X) :
    ∃ b : ℤ, ∀ D : SchemeWeilDivisor X,
      (b < row h t D → h.middle D ≤ h.middle (D - Finsupp.single t 1)) ∧
      (row h t D < 0 → h.middle (D - Finsupp.single t 1) ≤ h.middle D) := by
  let _ := curveOver k t
  have := h.prime_curve t
  obtain ⟨b, high⟩ := CurveBounds.bound h t
  refine ⟨b, fun D ↦ ?_⟩
  obtain ⟨L, eq⟩ := mk_surjective (h.line D)
  let I := prime t
  let P := (InvertibleSheaf.pullback I.subschemeι).obj L
  let N := L.tensorProduct (h.cartier t).toInvertibleSheaf
  have rep : LineBundleClass.mk N = h.line (D - Finsupp.single t 1) := by
    have e := h.line_add (D - Finsupp.single t 1) (Finsupp.single t 1)
    rw [sub_add_cancel, h.line_prime] at e
    rw [mk_tensorProduct, eq, e, inv_mul_cancel_right]
  let e : N.obj ≅ L.obj ⊗ I.sheaf :=
    L.tensorProductObjIso (h.cartier t).toInvertibleSheaf ≪≫
      whiskerLeftIso L.obj (eqToIso (h.cartier t).toInvertibleSheaf_obj)
  let u : L.obj ⊗ SheafOfModules.unit X.ringCatSheaf ≅ L.obj :=
    eqToIso (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm) ≪≫ ρ_ L.obj
  have ex := I.shortExact_tensor_toPushforwardSubscheme L.obj
  have vanish (n : ℕ) (small : Subsingleton (Cohomology P.obj n)) :
      Subsingleton (Cohomology (L.obj ⊗ I.pushforwardSubscheme) n) := by
    let E := (InvertibleSheaf.toFixedRankOne X).obj L
    have hE : E.obj.obj = L.obj := by
      rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
    rw [← hE]
    let iso := cohomologyBaseLinearEquivOfIso k (I.tensorPushforwardSubschemeIso E.obj) n
    have : Subsingleton (Cohomology ((pushforward I.subschemeι).obj
        ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E.obj).obj) n) := by
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj, hE, ← InvertibleSheaf.pullback_obj_obj]
      exact (I.subschemeι.cohomologyPushforwardBaseLinearEquiv k P.obj n).injective.subsingleton
    exact iso.injective.subsingleton
  let A := L.obj ⊗ I.sheaf
  let B := L.obj ⊗ SheafOfModules.unit X.ringCatSheaf
  have a : FiniteDimensional k (Cohomology A 1) :=
    (finiteDimensional_cohomology_congr k e 1).mp (h.coherent_finite N.obj 1)
  have b' : FiniteDimensional k (Cohomology B 1) :=
    (finiteDimensional_cohomology_congr k u 1).mpr (h.coherent_finite L.obj 1)
  have deg : row h t D = P.eulerDegree k := by
    rw [row, h.pairing_eq_degree, ← eq, intersectionNumber_def, pullback_mk, eulerDegree_mk]
  rw [h.middle_eq L eq, h.middle_eq N rep, (cohomologyBaseLinearEquivOfIso k e 1).finrank_eq,
    ← (cohomologyBaseLinearEquivOfIso k u 1).finrank_eq, deg]
  have steps := rank_step (k := k) ex a b'
  exact ⟨fun big ↦ Int.ofNat_le.mpr (steps.1 (vanish 1 (high P big))),
    fun neg ↦ Int.ofNat_le.mpr (steps.2 (vanish 0 (CurveBounds.low k P neg)))⟩

end Surfaces.Red.RegularSurface
