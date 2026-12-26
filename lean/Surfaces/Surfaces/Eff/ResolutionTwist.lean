/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ResolutionEvaluation
public import Surfaces.Eff.ResolutionVanishing

/-! # Constructing an approximation by twisting on a resolution -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

/-- The degree-one case of relative Serre vanishing needed here. One power
must work simultaneously over all affine opens downstairs. -/
@[expose] def RelativeSerreVanishing (k : Type u) [Field k] : Prop :=
  ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsNormalScheme Y] [IsIntegral Y]
    [IsNoetherian Y] [IsProper (Y ↘ Spec (.of k))]
    (A : Desingularization (Y ↘ Spec (.of k))) (G : A.Y.Modules), G.IsFinitePresentation →
    ∀ L : InvertibleSheaf A.Y, (LineBundleClass.mk L).IsAmple →
      ∃ n : ℕ, ∀ U : Y.Opens, IsAffineOpen U →
        Subsingleton (Cohomology ((G ⊗ (Ample.power L n).obj).restrict (A.σ ⁻¹ᵁ U).ι) 1)

/-- Only degree two of the relative cohomological dimension bound is used. -/
@[expose] def ResolutionDimensionOne (k : Type u) [Field k] : Prop :=
  ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsNormalScheme Y] [IsIntegral Y]
    [IsNoetherian Y] [IsProper (Y ↘ Spec (.of k))]
    (A : Desingularization (Y ↘ Spec (.of k))) (U : Y.Opens), IsAffineOpen U →
      ∀ K : (A.σ ⁻¹ᵁ U).toScheme.Modules, K.IsFinitePresentation → Subsingleton (Cohomology K 2)

/-- Twist to kill first cohomology, then tensor with the pullback of the
direct image of the inverse twist to recover G over the common open. -/
theorem resolutionApproximation {k : Type u} [Field k] (serre : RelativeSerreVanishing k)
    (dim : ResolutionDimensionOne k) : ResolutionApproximation k := by
  intro Y _ _ _ _ _ A G fp
  obtain ⟨l, hl⟩ := A.regular.ample
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective l
  obtain ⟨n, van⟩ := serre A G fp L hl
  let W : InvertibleSheaf A.Y := Ample.power L n
  let P := G ⊗ W.obj
  let N := (pushforward A.σ).obj W.dual.obj
  have := A.regular.proper
  have := isNoetherian_of_finiteType (A.Y ↘ Spec (.of k))
  have : N.IsFinitePresentation := coherent_surface_image A.regular A.σ A.comm W.dual.obj
  have hw : W.obj.IsFinitePresentation := InvertibleSheaf.isFinitePresentation_obj W
  have : P.IsFinitePresentation := by
    exact @TauCeti.SheafOfModules.isFinitePresentation_tensorObj
      _ _ _ _ A.Y.sheaf G W.obj fp hw
  have hb : (P ⊗ (pullback A.σ).obj N).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := A.Y.sheaf)
  obtain ⟨e, iso⟩ := ResolutionApproximation.evaluation A.σ G W
  exact ⟨_, hb, e, iso, fun U hu ↦
    ResolutionApproximation.on_preimage k A.σ P N U hu (van U hu) (dim A U hu)⟩

end Surfaces.Eff
