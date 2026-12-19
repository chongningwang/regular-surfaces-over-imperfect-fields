/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ThickeningFrame

/-! # A moving multiple of a square-zero prime gives a pencil

If every section vanishes on the prime, removing a copy leaves the
dimension of the space of sections unchanged. At the first jump a
section generates everywhere along the prime by degree zero.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules MonoidalCategory

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {i : CodimensionOnePoint X} {n : ℕ}

theorem generate_on_prime (h : RegularSurface k X) (i : CodimensionOnePoint X)
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (φ : L.obj ⟶ (prime i).pushforwardSubscheme)
    (nz : φ.app ⊤ s ≠ 0) : ((prime i).support : Set X) ⊆ L.obj.nonvanishingLocus s := by
  let _ := curveOver k i
  have := h.prime_curve i
  let I := prime i
  let u : Γ(I.subscheme, ⊤) := φ.app ⊤ s
  have field := isField_of_universallyClosed k (I.subscheme ↘ Spec (.of k))
  obtain ⟨v, eq⟩ := field.mul_inv_cancel (a := u) nz
  let M := Scheme.Modules.unit I.subscheme
  let g := (pushforward I.subschemeι).map (M.globalSectionsSmul v)
  apply LinearSystem.unit_lift I L (φ ≫ g) s
  rw [Hom.comp_app, ConcreteCategory.comp_apply, I.toPushforwardSubscheme_app, map_one]
  change (M.globalSectionsSmul v).app ⊤ u = (1 : Γ(I.subscheme, ⊤))
  exact (globalSectionsSmul_app_top_apply M v u).trans ((mul_comm v u).trans eq)

theorem generate_on_restriction (sq : h.entry i i = 0) {L : InvertibleSheaf X}
    (rep : mk L = h.line (n • primeDiv i))
    (φ : L.obj ⟶ L.obj ⊗ (prime i).pushforwardSubscheme)
    {s : Γ(L.obj, ⊤)} (nz : φ.app ⊤ s ≠ 0) :
    ((prime i).support : Set X) ⊆ L.obj.nonvanishingLocus s := by
  let _ := curveOver k i
  have := h.prime_curve i
  let I := prime i
  let P := (InvertibleSheaf.pullback I.subschemeι).obj L
  have deg : eulerDegree k (mk P) = 0 := by
    rw [show P = _ from rfl, ← pullback_mk, rep, line_nsmul, pullback_pow, degree_pow]
    change (n : ℤ) * eulerDegree k (normalLine h i) = 0
    rw [normal_degree, sq, mul_zero]
  obtain ⟨e⟩ := pushed_restriction I L
  have z : mk P = 1 := by
    apply degree_zero_section deg (show Γ(P.obj, ⊤) from e.hom.app ⊤ (φ.app ⊤ s))
    exact fun eq ↦ nz ((ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1
      (eq.trans (map_zero (e.hom.app ⊤).hom).symm))
  obtain ⟨a⟩ := LinearSystem.quotient_iso I L z
  exact generate_on_prime h i L s (φ ≫ a.hom) (fun eq ↦ nz
    ((ConcreteCategory.bijective_of_isIso (a.hom.app ⊤)).1
      (eq.trans (map_zero (a.hom.app ⊤).hom).symm)))

theorem remove_fixed (S : ShortComplex X.Modules) (ex : S.ShortExact)
    (zero : ∀ s : Γ(S.X₂, ⊤), S.g.app ⊤ s = 0)
    (finite : Module.Finite k (Cohomology S.X₁ 0)) :
    Module.finrank k (Cohomology S.X₂ 0) ≤ Module.finrank k (Cohomology S.X₁ 0) := by
  apply LinearMap.finrank_le_finrank_of_surjective (f := cohomologyMapBaseLinear k X S.f 0)
  rw [coe_cohomologyMapBaseLinear]
  intro x
  apply (exact_cohomologyMap_cohomologyMap ex 0 x).mp
  apply (cohomologyZeroEquiv S.X₃).injective
  rw [cohomologyZeroEquiv_cohomologyMap, zero, map_zero]

theorem moving_prime (sq : h.entry i i = 0) (L : InvertibleSheaf X)
    (rep : mk L = h.line (n • primeDiv i))
    (move : 1 < Module.finrank k (Cohomology L.obj 0)) :
    ∃ (m : ℕ) (M : InvertibleSheaf X) (s : Γ(M.obj, ⊤)),
      mk M = h.line ((m + 1) • primeDiv i) ∧
        ((prime i).support : Set X) ⊆ M.obj.nonvanishingLocus s := by
  induction n generalizing L with
  | zero =>
    have := h.integral
    rw [zero_smul, h.line_zero, ← mk_trivial] at rep
    obtain ⟨e⟩ := mk_eq_mk_iff.mp rep
    rw [(cohomologyBaseLinearEquivOfIso k e 0).finrank_eq,
      finrank_cohomology_zero_trivial_eq_one_of_surjective k h.constants.2] at move
    exact (lt_irrefl _ move).elim
  | succ n ih =>
    let I := prime i
    let φ : L.obj ⟶ L.obj ⊗ I.pushforwardSubscheme :=
      (ρ_ L.obj).inv ≫ L.obj ◁ I.toPushforwardSubscheme
    by_cases zero : ∀ s : Γ(L.obj, ⊤), φ.app ⊤ s = 0
    · let M := (h.cartier i).toInvertibleSheaf
      let N := L.tensorProduct M
      have line : mk N = h.line (n • primeDiv i) := by
        rw [mk_tensorProduct, rep, succ_nsmul, h.line_add, h.line_prime, inv_mul_cancel_right]
      apply ih N line
      let a : N.obj ≅ L.obj ⊗ I.sheaf := L.tensorProductObjIso M ≪≫
        whiskerLeftIso L.obj (eqToIso (h.cartier i).toInvertibleSheaf_obj)
      let b : L.obj ⊗ SheafOfModules.unit X.ringCatSheaf ≅ L.obj :=
        eqToIso (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm) ≪≫
          ρ_ L.obj
      have fa := (finiteDimensional_cohomology_congr k a 0).mp
        (h.cohomologyBounds.finite N 0 (by decide))
      rw [(cohomologyBaseLinearEquivOfIso k a 0).finrank_eq]
      rw [← (cohomologyBaseLinearEquivOfIso k b 0).finrank_eq] at move
      have yz (y : Γ(L.obj ⊗ SheafOfModules.unit X.ringCatSheaf, ⊤)) :
          (L.obj ◁ I.toPushforwardSubscheme).app ⊤ y = 0 := by
        obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso ((ρ_ L.obj).inv.app ⊤)).2 y
        exact zero s
      have le := remove_fixed (k := k) _ (I.shortExact_tensor_toPushforwardSubscheme L.obj) yz fa
      exact move.trans_le le
    push Not at zero
    obtain ⟨s, nz⟩ := zero
    exact ⟨n, L, s, rep, generate_on_restriction sq rep φ nz⟩

end Surfaces.Eff
