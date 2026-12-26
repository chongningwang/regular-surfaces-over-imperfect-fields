/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LogRestriction
public import Surfaces.Eff.BlowdownChern

/-! # A coherent cohomology bound for the length of a chain of contractions

For each proposed finite chain choose one affine cover trivializing all the
conormal bundles pulled back to its source. The logarithmic cocycles live in
one Čech cohomology space. Each exceptional line separates one class from
all the subsequent ones by restriction over its own constant field.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.Topology.CechOne Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

private theorem common_frames {X : Scheme.{u}} [X.IsSeparated] (S : Finset (LineBundleClass X))
    (R : LineBundleClass X → InvertibleSheaf X) :
    ∃ D : X → X.Opens, iSup D = ⊤ ∧ (∀ i, IsAffineOpen (D i)) ∧
      ∀ L ∈ S, Nonempty (LocalFrames D (R L)) := by
  classical
  have loc (x : X) : ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
      ∀ L ∈ S, ∃ s : Γ((R L).obj, U), Generates (R L) s := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨V, h, hx, _⟩ := exists_isAffineOpen_mem_and_subset
        (show x ∈ (⊤ : X.Opens) from trivial)
      exact ⟨V, hx, h, by simp⟩
    | @insert L S _ ih =>
      obtain ⟨U, h, aff, gen⟩ := ih
      obtain ⟨V, v, hv, s, hs⟩ := affine_frame (R L) x
      refine ⟨U ⊓ V, ⟨h, v⟩, aff.inf hv, fun M hm ↦ ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | mem
      · exact ⟨_, hs.restrict (homOfLE inf_le_right)⟩
      obtain ⟨t, ht⟩ := gen _ mem
      exact ⟨_, ht.restrict (homOfLE inf_le_left)⟩
  choose D hx aff gen using loc
  refine ⟨D, top_unique (fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩), aff, ?_⟩
  intro L hL
  choose s hs using fun x ↦ gen x L hL
  exact ⟨⟨s, hs⟩⟩

variable {k : Type u} [Field k]

open LocalFrames

/-- A sequence of contractions has length at most the dimension of differential
cohomology on the original model, also over imperfect fields. -/
theorem shortChains_hodge (A : Model k) :
    ShortChains (Module.finrank k (HodgeOne k A.X) + 1) A := by
  classical
  by_contra bad
  obtain ⟨S, bound⟩ := finite_tests_of_not_short.{u,u} _ bad
  have := A.regular.proper
  have : A.X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (A.X ↘ Spec (.of k))]
    infer_instance
  choose R rep using (mk_surjective (X := A.X))
  obtain ⟨D, cov, aff, frames⟩ := common_frames S R
  let F (L) (h : L ∈ S) := (frames L h).some
  let c (L : LineBundleClass A.X) : cechSpace k D :=
    if h : L ∈ S then toHomology _ _ ((F L h).cocycle k) else 0
  have detect : DetectsOn A S c := by
    intro t K _ e L hl twist
    let f := e.hom ≫ (RegularSurface.prime t).subschemeι
    obtain ⟨alg, sq⟩ := line_scalars (k := k) f
    have cover : (⨆ i, f ⁻¹ᵁ D i) = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, cov, Scheme.Hom.preimage_top]
    refine ⟨restrictionKernel sq D, ?_, ?_⟩
    · rw [show c L = _ from dite_eq_left hl, mem_kernel_iff _ aff]
      apply LineCharts.obstruction _ cover
      rw [← pullback_mk, rep]
      exact twist
    · intro M hm trivial
      rw [show c M = _ from dite_eq_left hm, mem_kernel_iff _ aff]
      apply LocalFrames.trivial
      rw [← pullback_mk, rep]
      exact trivial
  let E : cechSpace k D ≃ₗ[k] HodgeOne k A.X :=
    homologyCechComplexLinearEquiv D
      (fun s hs ↦ IsAffineOpen.finset_inf s hs fun i _ ↦ aff i) cov _ 1
  have := hodgeOne_finite A
  have := Module.Finite.equiv E.symm
  have impossible := bound _ c detect ⊤ (fun _ _ ↦ Submodule.mem_top)
  simp [E.finrank_eq] at impossible

theorem boundedBlowdowns (k : Type u) [Field k] : BoundedBlowdowns k :=
  fun A ↦ ⟨_, shortChains_hodge A⟩

end Surfaces.Eff
