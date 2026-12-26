/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DualizingPushforward
public import Surfaces.Eff.RationalTrace
public import Surfaces.Eff.EdgeTwo

/-! # Rational modifications preserve dualizing sheaves under direct image -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  [X.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [IsIntegral X] [IsIntegral Y] [IsNormalScheme X] [IsNormalScheme Y]
  (f : X ⟶ Y) [IsModification f] (amp : HasAmpleLine X) (dim : topologicalKrullDim Y = 2)
  (rat : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme)

include k amp dim rat

theorem rational_pullback_bijective (M : Y.Modules) [M.IsFinitePresentation] :
    Function.Bijective (f.cohomologyPullback M 2) := by
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  obtain ⟨fin, pts⟩ := noniso_finite (k := k) f dim
  refine ⟨rational_pullback_two (k := k) f amp dim rat M,
    ProperExcision.pullback_of_edge_surjective f M ?_ ?_⟩
  · obtain ⟨_, _, q, _, _⟩ := amp.finite_map (k := k)
    have dx := ((IsModification.birational f).topologicalKrullDim_eq_of_locallyOfFiniteType
      (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))).trans dim
    apply ProperExcision.edge_two_surjective f _ (B := fun U : Y.affineOpens ↦ U.val)
      (by simpa using Y.isBasis_affineOpens)
    · exact fun U ↦ rational_pullback_one (k := k) f amp dim rat M _ U.property
    intro U
    apply (ProperExcision.restrict_subsingleton _ _ _).mpr
    exact ResolutionDimensionOne.modification_vanishing dx q f U.val U.property _ 0
  intro S sub
  rw [← Set.biUnion_of_singleton S]
  exact (fin.subset sub).isClosed_biUnion (fun y hy ↦ pts y (sub hy))

theorem rational_dualizing_iso [f.IsOver (Spec (.of k))]
    {M : Y.Modules} [M.IsFinitePresentation] {N : X.Modules} [N.IsFinitePresentation]
    (d : DualizingAt k Y 2 M) (t : DualizingAt k X 2 N) :
    Nonempty (M ≅ (pushforward f).obj N) := by
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  obtain ⟨_, _, q, _, _⟩ := amp.finite_map (k := k)
  have := coherent_surface_image_of_projection q f (HomIsOver.comp_over (S := Spec (.of k))) N
  have e := dualizing_pushforward_of_bijective f
    (fun P _ ↦ rational_pullback_bijective (k := k) f amp dim rat P) t
  obtain ⟨a, ha⟩ := d
  obtain ⟨b, hb⟩ := e
  exact ⟨(trace_iso_unique a b ha hb).exists.choose⟩

end Surfaces.Eff
