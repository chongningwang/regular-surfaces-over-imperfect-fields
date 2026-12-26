/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SerreChart
public import Surfaces.Eff.SerreCover

/-! # Relative Serre vanishing and excision on surface resolutions -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules Surfaces.Red Surfaces.Red.Ample
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

/-- Choose a common power on the resolution and a common exponent for a finite
affine cover of the base. The higher direct image then vanishes everywhere. -/
theorem relativeSerreVanishing (k : Type u) [Field k] : RelativeSerreVanishing k := by
  classical
  intro Y _ _ _ _ _ A G fp L amp
  have := A.regular.proper
  have := isNoetherian_of_finiteType (A.Y ↘ Spec (.of k))
  obtain ⟨b, P, ι, fin, s, _, rep, cov, aff⟩ := common_exponent amp
  choose U hu mem _ using fun y : Y ↦
    exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨S, hs⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ (U y : Set Y))
    (fun y ↦ (U y).isOpen) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, mem y⟩)
  have cover : (⨆ y : S, U y.val) = ⊤ := by
    refine top_unique fun y _ ↦ ?_
    obtain ⟨z, hz, hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hy⟩
  obtain ⟨n, van⟩ := (eventually_all.mpr fun y : S ↦
    RelativeSerreVanishing.chart A (U y.val) (hu _) ⟨⟨_, mem _⟩⟩ P s cov aff G).exists
  have hp := InvertibleSheaf.isFinitePresentation_obj (power P n)
  have : (G ⊗ (power P n).obj).IsFinitePresentation :=
    @TauCeti.SheafOfModules.isFinitePresentation_tensorObj _ _ _ _ A.Y.sheaf _ _ fp hp
  have all := RelativeSerreVanishing.all_affines A.σ (G ⊗ (power P n).obj)
    (fun y : S ↦ U y.val) (fun y ↦ hu _) cover van
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk (power L (b * n)) = mk (power P n) by
    rw [power_mk, power_mk, rep, pow_mul])
  refine ⟨b * n, fun V hv ↦ ?_⟩
  let d := (restrictFunctor (A.σ ⁻¹ᵁ V).ι).mapIso (whiskerLeftIso G e)
  have a := (cohomologyFunctor (A.σ ⁻¹ᵁ V).toScheme 1).mapIso d
  exact @Equiv.subsingleton _ _ a.addCommGroupIsoToAddEquiv.toEquiv (all V hv)

/-- Degree-two excision needs no additional geometric hypotheses. -/
theorem resolutionExcision (k : Type u) [Field k] : ProperExcision k :=
  properExcision_of_relativeSerre (relativeSerreVanishing k)

theorem resolutionOpenDuality (k : Type u) [Field k] : OpenDuality k :=
  ProperExcision.openDuality (resolutionExcision k)

end Surfaces.Eff
