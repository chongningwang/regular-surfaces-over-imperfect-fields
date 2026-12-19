/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootPresentation
public import Surfaces.Eff.JacobianTransform

/-! # Differentiating a root equation on a birational model
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Surfaces.Red.Canonical Modification Scheme.CartierDivisor WeilDivisor

variable {k : Type u} [Field k] {S Y : Scheme.{u}} [S.Over (Spec (.of k))]

theorem principal_order [IsIntegral S] [IsNoetherian S] (s : RegularSurface k S)
    (a : S.functionFieldˣ) :
    ∃ P, s.line P = 1 ∧ ∀ i : CodimensionOnePoint S, P i = S.ord (a : S.functionField) (i : S) := by
  have := s.factorial
  let Q := Scheme.principalCartierDivisor S a
  refine ⟨Q.toWeilDivisor, Additive.ofMul.injective ?_, fun i ↦ ?_⟩
  · rw [← s.line_compat, weilToLineBundleClassHom_toWeilDivisor,
      show Q = _ from rfl, toLineBundleClass_principalCartierDivisor]
  change coeff (Scheme.principalCartierDivisor S _).toWeilDivisor _ = _
  erw [toWeilDivisor_principalCartierDivisor (Additive.ofMul a),
    OrderSystem.coeff_principalDivisor, OrderSystem.ofScheme_ord, SchemeWeilDivisor.orderAt_apply]
  rfl

section

variable [IsIntegral S] [IsNoetherian S] [IsIntegral Y] [IsNoetherian Y]
  [IsNormalScheme Y] (μ : S ⟶ Y) [IsModification μ] {p : ℕ}

theorem order_strict (i : CodimensionOnePoint Y) (a : Y.functionField) :
    S.ord (μ.functionFieldMap.hom a) (strictPrime μ i : S) = Y.ord a (i : Y) := by
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨U, mem, iso⟩ := iso_near μ (i : Y)
  have im := strictPrime_image μ i
  rw [ord_over_iso μ U (im.symm ▸ mem : μ (strictPrime μ i : S) ∈ U), im]

theorem RootPresentation.strict {H : SchemeWeilDivisor S} {z : Y.functionField}
    (pres : RootPresentation p H (μ.functionFieldMap.hom z)) (i : CodimensionOnePoint Y) :
    ∃ u v w : Y.functionField, u ≠ 0 ∧ Y.ord u (i : Y) = H (strictPrime μ i) ∧
      v ∈ localRing i ∧ z = u ^ p * v + w ^ p := by
  obtain ⟨a, b, c, na, val, reg, eq⟩ := pres (strictPrime μ i)
  obtain ⟨u, rfl⟩ := (Modification.bijective μ).2 a
  obtain ⟨v, rfl⟩ := (Modification.bijective μ).2 b
  obtain ⟨w, rfl⟩ := (Modification.bijective μ).2 c
  refine ⟨u, v, w, fun e ↦ na (by rw [e]; exact map_zero μ.functionFieldMap.hom),
    (order_strict μ i u).symm.trans val, ?_, μ.functionFieldMap.hom.injective ?_⟩
  · rw [mem_localRing_iff, ← order_strict μ]
    exact regular_order _ reg
  rw [map_add, map_mul, map_pow, map_pow]
  exact eq

theorem DeterminantDivisor.on_resolution {E : Type u} [Field E] [Algebra E Y.functionField]
    [ExpChar Y.functionField p] {n : ℕ} {C : SchemeWeilDivisor Y} {x : Fin n → Y.functionField}
    (det : DeterminantDivisor E p x C) (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (bases : LocalBases E Y (Fin n)) (s : RegularSurface k S)
    (β : Y ⟶ Spec (.of k)) [LocallyOfFiniteType β] {H : SchemeWeilDivisor S} {z : Y.functionField}
    (pres : RootPresentation p H (μ.functionFieldMap.hom z))
    (ne : z ∉ Set.range (algebraMap E Y.functionField)) :
    ∃ P, s.line P = 1 ∧ ∀ i : CodimensionOnePoint S, ¬ IsClosed {μ (i : S)} →
      (p : ℤ) * H i ≤ P i + Modification.strict μ C i := by
  obtain ⟨a, lo⟩ := det.derivative hp ht bases ne
  obtain ⟨P, line, coeff⟩ := principal_order s (Units.map μ.functionFieldMap.hom a)
  refine ⟨P, line, fun i nc ↦ ?_⟩
  obtain ⟨t, rfl⟩ := of_not_not (mt (closed_of_not_strict μ β s.dimension i) nc)
  obtain ⟨u, v, w, nu, val, reg, eq⟩ := pres.strict μ t
  rw [strict_coeff, coeff, ← val]
  exact (lo t u v w nu reg eq).trans_eq (congrArg (· + C t) (order_strict μ t a).symm)

end

end Surfaces.Eff
