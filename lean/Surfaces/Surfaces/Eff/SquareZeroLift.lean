/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowdownStep

/-! # Lifting a section from a curve of square zero

The curve has genus zero by adjunction and divisibility over its field
of constants. Its normal bundle has degree zero and is trivial. Choose
a multiple minimizing the first cohomology dimension. At the next step
the connecting map vanishes, so sections on the curve lift.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules MonoidalCategory
open CategoryTheory.ShortComplex

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K : SchemeWeilDivisor X} {i : CodimensionOnePoint X}

theorem sections_surjective_of_min {S : ShortComplex X.Modules} (ex : S.ShortExact)
    (a : FiniteDimensional k (Cohomology S.X₁ 1)) (b : FiniteDimensional k (Cohomology S.X₂ 1))
    (rest : Subsingleton (Cohomology S.X₃ 1))
    (le : Module.finrank k (Cohomology S.X₁ 1) ≤ Module.finrank k (Cohomology S.X₂ 1)) :
    Function.Surjective ⇑(S.g.app ⊤) := by
  have sur : Function.Surjective (cohomologyMapBaseLinear k X S.f 1) := by
    rw [coe_cohomologyMapBaseLinear]
    exact fun y ↦ (exact_cohomologyMap_cohomologyMap ex 1 y).mp (Subsingleton.elim _ _)
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le.antisymm (LinearMap.finrank_le_finrank_of_surjective sur))).mpr sur
  rw [coe_cohomologyMapBaseLinear] at inj
  have z (y) : cohomologyδ ex 0 1 rfl y = 0 := by
    apply inj
    rw [map_zero]
    exact (exact_cohomologyδ_cohomologyMap ex 0 1 rfl _).mpr ⟨y, rfl⟩
  intro t
  obtain ⟨s, eq⟩ := (exact_cohomologyMap_cohomologyδ ex 0 1 rfl _).mp
    (z ((cohomologyZeroEquiv S.X₃).symm t))
  exact ⟨cohomologyZeroEquiv S.X₂ s, by
    rw [← cohomologyZeroEquiv_cohomologyMap, eq, AddEquiv.apply_symm_apply]⟩

theorem zero_genus (th : h.SerreTheory K) (sq : h.entry i i = 0)
    (neg : row h i K < 0) : curveGenus k i = 0 := by
  let _ := curveOver k i
  have := h.prime_curve i
  have div := finrank_cohomology_zero_trivial_dvd_finrank_cohomology k
    (isField_of_universallyClosed k ((prime i).subscheme ↘ Spec (.of k)))
    (InvertibleSheaf.trivial (prime i).subscheme).obj 1
  by_contra ne
  have ge : weight k i ≤ (curveGenus k i : ℤ) :=
    Int.ofNat_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) div)
  have := th.adjunction i
  omega

theorem restrict_multiple (th : h.SerreTheory K) (sq : h.entry i i = 0)
    (neg : row h i K < 0) {n : ℕ} {L : InvertibleSheaf X}
    (rep : mk L = h.line (n • primeDiv i)) :
    let _ := curveOver k i
    let P := (InvertibleSheaf.pullback (prime i).subschemeι).obj L
    mk P = 1 ∧ Subsingleton (Cohomology P.obj 1) := by
  intro _ P
  have := h.prime_curve i
  have gen := zero_genus th sq neg
  have deg : LineBundleClass.eulerDegree k (mk P) = 0 := by
    rw [show P = _ from rfl, ← pullback_mk, rep, ← intersectionNumber_def, ← h.pairing_eq_degree]
    change row h i _ = _
    rw [map_nsmul, row_prime, sq, smul_zero]
  have pos : 0 < Module.finrank k (Cohomology P.obj 0) := by
    rw [eulerDegree_mk, InvertibleSheaf.eulerDegree_eq_finrank_sub] at deg
    have low := h.weight_positive i
    change (0 : ℤ) < Module.finrank k
      (Cohomology (InvertibleSheaf.trivial (prime i).subscheme).obj 0) at low
    change Module.finrank k
      (Cohomology (InvertibleSheaf.trivial (prime i).subscheme).obj 1) = 0 at gen
    omega
  rw [finrank_cohomology_zero_eq_finrank_globalSections] at pos
  have : Nontrivial Γ(P.obj, ⊤) := Module.nontrivial_of_finrank_pos pos
  obtain ⟨s, ne⟩ := exists_ne (0 : Γ(P.obj, ⊤))
  have one := degree_zero_section deg s ne
  refine ⟨one, ?_⟩
  obtain ⟨e⟩ := mk_eq_mk_iff.mp
    (show mk P = mk (InvertibleSheaf.trivial _) from one)
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    (X := (prime i).subscheme) (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le 1
  have : Subsingleton (Cohomology (InvertibleSheaf.trivial (prime i).subscheme).obj 1) :=
    Module.finrank_zero_iff.mp gen
  exact (cohomologyBaseLinearEquivOfIso k e 1).injective.subsingleton

theorem middle_min (h : RegularSurface k X) (D : SchemeWeilDivisor X) :
    ∃ n : ℕ, h.middle (n • D) ≤ h.middle ((n + 1) • D) := by
  let P (z : ℤ) := ∃ n : ℕ, z = h.middle (n • D)
  have low (z) (hz : P z) : 0 ≤ z := by
    obtain ⟨n, rfl⟩ := hz
    obtain ⟨L, e⟩ := mk_surjective (h.line (n • D))
    rw [h.middle_eq L e]
    exact Int.natCast_nonneg _
  obtain ⟨_, ⟨n, rfl⟩, least⟩ := Int.exists_least_of_bdd (P := P) ⟨0, low⟩ ⟨_, 0, rfl⟩
  exact ⟨n, least _ ⟨_, rfl⟩⟩

theorem multiple_lift (th : h.SerreTheory K) (sq : h.entry i i = 0)
    (neg : row h i K < 0) :
    ∃ (n : ℕ) (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)),
      mk L = h.line ((n + 1) • primeDiv i) ∧
        ((prime i).support : Set X) ⊆ L.obj.nonvanishingLocus s := by
  obtain ⟨n, low⟩ := middle_min h (primeDiv i)
  obtain ⟨L, eq⟩ := mk_surjective (h.line ((n + 1) • primeDiv i))
  let _ := curveOver k i
  let I := prime i
  let P := (InvertibleSheaf.pullback I.subschemeι).obj L
  have rest : mk P = 1 ∧ Subsingleton (Cohomology P.obj 1) := restrict_multiple th sq neg eq
  suffices Function.Surjective (Scheme.Modules.Hom.app
      ((ρ_ L.obj).inv ≫ L.obj ◁ I.toPushforwardSubscheme) ⊤) by
    obtain ⟨s, mem⟩ := LinearSystem.lifting_section I L rest.1 this
    exact ⟨n, L, s, eq, mem⟩
  let M := (h.cartier i).toInvertibleSheaf
  let N := L.tensorProduct M
  have rep : mk N = h.line (n • primeDiv i) := by
    rw [mk_tensorProduct, eq, succ_nsmul, h.line_add, h.line_prime, inv_mul_cancel_right]
  let a : N.obj ≅ L.obj ⊗ I.sheaf :=
    L.tensorProductObjIso M ≪≫ whiskerLeftIso L.obj (eqToIso (h.cartier i).toInvertibleSheaf_obj)
  let b : L.obj ⊗ SheafOfModules.unit X.ringCatSheaf ≅ L.obj :=
    eqToIso (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm) ≪≫ ρ_ L.obj
  have fa := (finiteDimensional_cohomology_congr k a 1).mp (th.finite N 1 (by decide))
  have fb := (finiteDimensional_cohomology_congr k b 1).mpr (th.finite L 1 (by decide))
  have sub : Subsingleton (Cohomology (L.obj ⊗ I.pushforwardSubscheme) 1) := by
    let E := (InvertibleSheaf.toFixedRankOne X).obj L
    have hE : E.obj.obj = L.obj := by
      rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
    have := rest.2
    rw [← hE]
    have : Subsingleton (Cohomology ((pushforward I.subschemeι).obj
        ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E.obj).obj) 1) := by
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj, hE, ← InvertibleSheaf.pullback_obj_obj]
      exact (I.subschemeι.cohomologyPushforwardBaseLinearEquiv k P.obj 1).injective.subsingleton
    exact (cohomologyBaseLinearEquivOfIso k (I.tensorPushforwardSubschemeIso E.obj) 1).injective
      |>.subsingleton
  have le : Module.finrank k (Cohomology (L.obj ⊗ I.sheaf) 1) ≤
      Module.finrank k (Cohomology (L.obj ⊗ SheafOfModules.unit X.ringCatSheaf) 1) := by
    rw [← (cohomologyBaseLinearEquivOfIso k a 1).finrank_eq,
      (cohomologyBaseLinearEquivOfIso k b 1).finrank_eq]
    rw [h.middle_eq N rep, h.middle_eq L eq] at low
    exact Int.ofNat_le.mp low
  exact (sections_surjective_of_min (I.shortExact_tensor_toPushforwardSubscheme L.obj)
    fa fb sub le).comp (ConcreteCategory.bijective_of_isIso ((ρ_ L.obj).inv.app ⊤)).2

end Surfaces.Eff
