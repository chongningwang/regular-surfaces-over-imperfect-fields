/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NormalThickening
public import Surfaces.Eff.FiberConnected

/-! # Induction on an effective divisor and cohomology in degree two

The induction adds one prime at a time. Exactness of the Cartier
layer sequence applies also to reducible and nonreduced curves.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor MonoidalCategory

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {I : X.IdealSheafData}

include h in
theorem cartier_induction (P : X.IdealSheafData → Prop) (zero : P ⊤)
    (add : ∀ (J : X.IdealSheafData), J.IsEffectiveCartier → P J →
      ∀ i : CodimensionOnePoint X, P (J * prime i)) (eff : I.IsEffectiveCartier) : P I := by
  classical
  have := h.integral
  have := h.proper
  have := h.regularScheme
  have := h.factorial
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let D := eff.toCartierDivisor.toWeilDivisor
  let Q (A : SchemeWeilDivisor X) := ∃ (J : X.IdealSheafData) (c : J.IsEffectiveCartier),
    c.toCartierDivisor.toWeilDivisor = A ∧ ∀ L : X.IdealSheafData,
      L.IsEffectiveCartier → P L → P (L * J)
  have z : Q 0 := by
    refine ⟨⊤, isEffectiveCartier_top X, ?_, fun L _ hp ↦ ?_⟩
    · rw [IsEffectiveCartier.toCartierDivisor_top, toWeilDivisor_eq_zero_iff]
    · exact (mul_one L).symm ▸ hp
  have plus {A B} (p : Q A) (q : Q B) : Q (A + B) := by
    obtain ⟨J, c, rfl, hj⟩ := p
    obtain ⟨K, d, rfl, hk⟩ := q
    refine ⟨J * K, TauCeti.isEffectiveCartier_mul c d, ?_, fun L el pl ↦ ?_⟩
    · rw [IsEffectiveCartier.toCartierDivisor_mul c d, ← toWeilDivisorHom_apply, map_add,
        toWeilDivisorHom_apply, toWeilDivisorHom_apply]
    rw [← mul_assoc]
    exact hk _ (TauCeti.isEffectiveCartier_mul el c) (hj L el pl)
  have single (t : CodimensionOnePoint X) (n : ℕ) : Q (Finsupp.single t (n : ℤ)) := by
    induction n with
    | zero => simpa using z
    | succ n ih =>
      rw [Nat.cast_succ, Finsupp.single_add]
      refine plus ih ⟨prime t, h.cartier t, ?_, fun L el pl ↦ add L el pl t⟩
      rw [WeilDivisor.single_eq_zsmul_ofPoint, one_smul]
      exact toWeilDivisor_toCartierDivisor_vanishingIdeal_closure_singleton t
  have nn : 0 ≤ D := (isEffective_iff_toWeilDivisor_nonneg _).mp eff.isEffective_toCartierDivisor
  have sum (S : Finset (CodimensionOnePoint X)) : Q (∑ t ∈ S, Finsupp.single t (D t)) := by
    induction S using Finset.induction_on with
    | empty => simpa using z
    | @insert j S hj ih =>
      rw [Finset.sum_insert hj]
      have p := single j (D j).toNat
      rw [Int.toNat_of_nonneg (show 0 ≤ D j from nn j)] at p
      exact plus p ih
  have result : Q (D.sum Finsupp.single) := sum D.support
  rw [Finsupp.sum_single] at result
  obtain ⟨J, c, eq, mem⟩ := result
  have last : P (1 * J) := mem ⊤ (isEffectiveCartier_top X) zero
  rwa [one_mul, (c.toCartierDivisor_eq_iff eff).mp (toWeilDivisor_injective eq)] at last

include h in
theorem cartier_vanish (eff : I.IsEffectiveCartier) :
    Subsingleton (Cohomology I.pushforwardSubscheme 2) := by
  refine cartier_induction h (fun J ↦ Subsingleton (Cohomology J.pushforwardSubscheme 2))
    ?_ ?_ eff
  · let J : X.IdealSheafData := ⊤
    let _ : J.subscheme.Over (Spec (.of k)) := ⟨J.subschemeι ≫ X ↘ Spec (.of k)⟩
    have : J.subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
    have : IsEmpty J.subscheme := (J.subschemeι.ker_eq_top_iff_isEmpty).mp
      (by rw [ker_subschemeι])
    have := subsingleton_cohomology_succ_of_isAffine (unit J.subscheme) 1
    exact (J.subschemeι.cohomologyPushforwardBaseLinearEquiv k
      (unit J.subscheme) 2).injective.subsingleton
  intro J d ih i
  obtain ⟨f, g, z, ex, -⟩ := cartier_layer d (h.cartier i)
  refine subsingleton_cohomology_X₂ ex 2 ?_ ih
  let _ := curveOver k i
  let L := d.toInvertibleSheaf
  let M := (InvertibleSheaf.pullback (prime i).subschemeι).obj L
  have := h.cohomologyBounds.vanish i M
  obtain ⟨e⟩ := pushed_restriction (prime i) L
  change Subsingleton (Cohomology (J.sheaf ⊗ (prime i).pushforwardSubscheme) 2)
  rw [← d.toInvertibleSheaf_obj]
  exact ((cohomologyBaseLinearEquivOfIso k e 2).trans
    ((prime i).subschemeι.cohomologyPushforwardBaseLinearEquiv k M.obj 2)).injective.subsingleton

end Surfaces.Eff
