/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.StrictOrders
public import Surfaces.Red.Canonical.Global

/-! # Canonical divisors from duality on the isomorphism locus

TraceExcision supplies the sheaf comparison on the common open. The strict
coefficients are obtained from a single change of rational trivialization.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification

/-- Compatibility of top duality on the isomorphism locus. On this open,
pushforward simply identifies the two copies of the open. -/
@[expose] def OpenDuality (F : Type u) [Field F] : Prop :=
  ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of F))] [IsNormalScheme Y] [IsIntegral Y]
    [IsNoetherian Y] [IsProper (Y ↘ Spec (.of F))]
    (A : Desingularization (Y ↘ Spec (.of F))) (D : SchemeWeilDivisor Y)
    (Ω : InvertibleSheaf A.Y),
    let _ := A.regular.integral
    let _ : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
      fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
    Canonical.TopDual F Y D.sheaf → IsCanonical F A.Y Ω →
      Nonempty (D.sheaf.restrict A.σ.isoLocus.ι ≅
        ((Scheme.Modules.pushforward A.σ).obj Ω.obj).restrict A.σ.isoLocus.ι)

/-- Restriction of a canonical divisor on a resolution to the codimension-one
points of the target. A rational trivialization on the isomorphism locus
yields the same coefficients on the two surfaces. -/
@[expose] def WeilRestriction (F : Type u) [Field F] : Prop :=
  ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of F))] [IsNormalScheme Y] [IsIntegral Y]
    [IsNoetherian Y] [IsProper (Y ↘ Spec (.of F))]
    (A : Desingularization (Y ↘ Spec (.of F))) (D : SchemeWeilDivisor Y)
    (Ω : InvertibleSheaf A.Y),
    let _ := A.regular.integral
    let _ : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
      fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
    Canonical.TopDual F Y D.sheaf → IsCanonical F A.Y Ω →
      ∃ K, A.regular.line K = mk Ω ∧ ∀ j, K (strictPrime A.σ j) = D j

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor WeilDivisor

/-- Match all coefficients with one principal Cartier correction upstairs. -/
theorem OpenDuality.weil {F : Type u} [Field F] (h : OpenDuality F) : WeilRestriction F := by
  intro Y _ _ _ _ _ A D Ω int dvr dual can
  have := A.regular.proper
  have := A.regular.regularScheme
  have := isNoetherian_of_finiteType (A.Y ↘ Spec (.of F))
  have (i : CodimensionOnePoint A.Y) : IsDiscreteValuationRing (A.Y.presheaf.stalk (i : A.Y)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨Q, rep⟩ := toLineBundleClass_surjective (mk Ω)
  obtain ⟨iso⟩ := toLineBundleClass_eq_mk_iff.mp rep
  let e := iso.symm ≪≫ Canonical.Normal.sheafIsoToWeilDivisor Q
  obtain ⟨u⟩ := h A D Ω dual can
  let v := (Scheme.Modules.restrictFunctor A.σ.isoLocus.ι).mapIso
    ((Scheme.Modules.pushforward A.σ).mapIso e)
  obtain ⟨a⟩ := OpenComparison.sections (U := A.σ.isoLocus) (u ≪≫ v)
  obtain ⟨c, hc⟩ := OpenComparison.coefficients A.σ (D := D) (R := Q.toWeilDivisor) a
  let P := Q + Scheme.principalCartierDivisor A.Y c
  refine ⟨P.toWeilDivisor, ?_, fun j ↦ ?_⟩
  · have := A.regular.factorial
    apply Additive.ofMul.injective
    rw [← A.regular.line_compat, weilToLineBundleClassHom_toWeilDivisor]
    unfold P
    rw [toLineBundleClass_add, toLineBundleClass_principalCartierDivisor, mul_one, rep]
  unfold P
  erw [← toWeilDivisorHom_apply, map_add, toWeilDivisorHom_apply, toWeilDivisorHom_apply,
    toWeilDivisor_principalCartierDivisor (Additive.ofMul c)]
  change coeff (Q.toWeilDivisor + _) _ = _
  rw [coeff_add, OrderSystem.coeff_principalDivisor, OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply]
  exact hc j

end Surfaces.Eff
