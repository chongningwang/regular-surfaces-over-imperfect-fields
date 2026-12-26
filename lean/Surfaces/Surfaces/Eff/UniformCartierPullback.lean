/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PartsFrobenius
public import Surfaces.Red.Models.Resolution.Cartier

/-! # Uniform injectivity on Cartier pullbacks -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Modification
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

namespace Surfaces.Eff.Parts

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
  [IsNormalScheme Y] [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]

include k in
/-- Choose the threshold before the normal modification. The Cartier divisor
on the model represents the pullback of the given multiple. -/
theorem uniform_cartier (amp : HasAmpleLine Y) (D : Scheme.CartierDivisor Y)
    (pos : 0 ≤ D.toWeilDivisor) (hit : ∃ t, 0 < D.toWeilDivisor t)
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∀ {Z : Scheme.{u}} [IsIntegral Z] [IsNoetherian Z]
      [IsNormalScheme Z] (π : Z ⟶ Y) [IsModification π],
      letI := charP_of_injective_ringHom (algebraMap k Y.functionField).injective p
      letI := charP_of_injective_ringHom π.functionFieldMap.hom.injective p
      letI : ∀ i : CodimensionOnePoint Z, IsDiscreteValuationRing (Z.presheaf.stalk (i : Z)) :=
        fun i ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
      ∃ P : Scheme.CartierDivisor Z, IsCartierPullback π (m • D) P ∧
        P.toLineBundleClass = LineBundleClass.pullback π (m • D).toLineBundleClass ∧
        Function.Injective (frobenius p P.toWeilDivisor) := by
  obtain ⟨n, hn⟩ := uniform_injective (k := k) amp _ pos hit p
  refine ⟨n, ?_⟩
  intro m le Z _ _ _ π _
  have := charP_of_injective_ringHom (algebraMap k Y.functionField).injective p
  have := charP_of_injective_ringHom π.functionFieldMap.hom.injective p
  have : ∀ i : CodimensionOnePoint Z, IsDiscreteValuationRing (Z.presheaf.stalk (i : Z)) :=
    fun i ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨P, pull, line, -⟩ := cartier_pullback π (m • D)
  refine ⟨P, pull, line, hn m le π _ (fun i ↦ ?_)⟩
  rw [strict_coefficient π pull, ← toWeilDivisorHom_apply, map_nsmul, toWeilDivisorHom_apply]

end Surfaces.Eff.Parts
