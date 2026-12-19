/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Adjunction
public import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic

/-! # The restriction sequence and adjunction via surface Serre duality -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass
open Scheme.Modules

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Finiteness on the surface and vanishing above dimension one on the prime curves. -/
structure CohomologyBounds (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    Prop where
  finite : ∀ L : InvertibleSheaf X, ∀ i < 3, FiniteDimensional k (Cohomology L.obj i)
  vanish : ∀ t : CodimensionOnePoint X, ∀ L : InvertibleSheaf (prime t).subscheme,
    Subsingleton (Cohomology L.obj 2)

/-- The dimensions in Serre duality for all line bundles on the surface. -/
@[expose] def SerreRanks (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (ω : LineBundleClass X) : Prop :=
  ∀ L M : InvertibleSheaf X, LineBundleClass.mk L * LineBundleClass.mk M = ω → ∀ i ≤ 2,
    Module.finrank k (Cohomology L.obj i) = Module.finrank k (Cohomology M.obj (2 - i))

abbrev chi (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (a : LineBundleClass X) := LineBundleClass.eulerCharBelow k a 3

theorem chi_dual {a b ω : LineBundleClass X} (dual : SerreRanks k ω) (eq : a * b = ω) :
    chi k a = chi k b := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨M, rfl⟩ := mk_surjective b
  have d := dual L M eq
  simp only [chi, eulerCharBelow_mk, Scheme.Modules.eulerCharBelow_succ,
    Scheme.Modules.eulerCharBelow_zero, d 0 (by decide), d 1 (by decide), d 2 (by decide)]
  simp only [Nat.reduceSub, Nat.sub_zero]
  ring

variable (h : RegularSurface k X)

theorem restrict_chi (bounds : CohomologyBounds k X) (t : CodimensionOnePoint X)
    (a : LineBundleClass X) :
    let _ := curveOver k t
    chi k a = chi k (a * LineBundleClass.mk (h.cartier t).toInvertibleSheaf) +
      LineBundleClass.eulerCharBelow k (LineBundleClass.pullback (prime t).subschemeι a) 2 := by
  intro over
  obtain ⟨L, rfl⟩ := mk_surjective a
  let I := prime t
  let E := (InvertibleSheaf.toFixedRankOne X).obj L
  have hE : E.obj.obj = L.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  let N := InvertibleSheaf.tensorProduct L (h.cartier t).toInvertibleSheaf
  let e : N.obj ≅ L.obj ⊗ I.sheaf :=
    InvertibleSheaf.tensorProductObjIso L (h.cartier t).toInvertibleSheaf ≪≫
      whiskerLeftIso L.obj (eqToIso (h.cartier t).toInvertibleSheaf_obj)
  let u : L.obj ⊗ SheafOfModules.unit X.ringCatSheaf ≅ L.obj :=
    eqToIso (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm) ≪≫ ρ_ L.obj
  have ex := I.shortExact_tensor_toPushforwardSubscheme L.obj
  have fin₁ (i : ℕ) (hi : i < 3) (_ : 0 < i) :
      FiniteDimensional k (Cohomology (L.obj ⊗ I.sheaf) i) :=
    (finiteDimensional_cohomology_congr k e i).mp (bounds.finite N i hi)
  have fin₂ (i : ℕ) (hi : i < 3) :
      FiniteDimensional k (Cohomology (L.obj ⊗ SheafOfModules.unit X.ringCatSheaf) i) :=
    (finiteDimensional_cohomology_congr k u i).mpr (bounds.finite L i hi)
  let P := (InvertibleSheaf.pullback I.subschemeι).obj L
  have van := bounds.vanish t P
  have ev := I.eulerCharBelow_tensor_pushforwardSubscheme k E.obj
  have ep : ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E.obj).obj = P.obj := by
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, hE, InvertibleSheaf.pullback_obj_obj]
  have v : Subsingleton (Cohomology (L.obj ⊗ I.pushforwardSubscheme) 2) := by
    rw [← hE]
    let eqv := cohomologyBaseLinearEquivOfIso k (I.tensorPushforwardSubschemeIso E.obj) 2
    have vv : Subsingleton (Cohomology
        ((Scheme.Modules.pushforward I.subschemeι).obj
          ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E.obj).obj) 2) := by
      rw [ep]
      exact (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv I.subschemeι k
        P.obj 2).injective.subsingleton
    exact eqv.injective.subsingleton
  have δ : cohomologyδBaseLinear k X ex 2 3 rfl = 0 :=
    LinearMap.ext fun x ↦ by
      have vx : x = 0 := @Subsingleton.elim _ v x 0
      rw [vx, map_zero, LinearMap.zero_apply]
  have seq := eulerCharBelow_eq_add_of_cohomologyδ_eq_zero k ex 2 fin₁ fin₂ δ
  change Scheme.Modules.eulerCharBelow k X (L.obj ⊗ SheafOfModules.unit X.ringCatSheaf) 3 =
    Scheme.Modules.eulerCharBelow k X (L.obj ⊗ I.sheaf) 3 +
    Scheme.Modules.eulerCharBelow k X (L.obj ⊗ I.pushforwardSubscheme) 3 at seq
  have ev' := ev 2
  rw [hE, ep] at ev'
  rw [eulerCharBelow_congr k u, eulerCharBelow_congr k e.symm,
    Scheme.Modules.eulerCharBelow_succ k (L.obj ⊗ I.pushforwardSubscheme) 2,
    Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, add_zero, ev'] at seq
  rw [chi, chi, ← mk_tensorProduct, pullback_mk, eulerCharBelow_mk, eulerCharBelow_mk,
    eulerCharBelow_mk]
  exact seq

end Surfaces.Red.RegularSurface
