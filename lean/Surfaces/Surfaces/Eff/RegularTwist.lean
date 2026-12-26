/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RegularVanishing
public import Surfaces.Eff.CanonicalExists
public import Surfaces.Eff.ContractionH0
public import Surfaces.Red.Intersection.CartierPairing
public import Surfaces.Red.Duality.Symmetry
public import Surfaces.Red.Duality.Serre

/-! # Uniform vanishing of negative twists on modifications of a regular surface -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red
open Filter

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X W : Scheme.{u}} [X.Over (Spec (.of k))]
  (r : RegularSurface k X)

include r in
theorem regular_pull_h1 [IsIntegral W] [IsNormalScheme W]
    (π : W ⟶ X) [IsModification π] (L : InvertibleSheaf X)
    (van : Subsingleton (Cohomology L.obj 1)) :
    Subsingleton (Cohomology ((pullback π).obj L.obj) 1) := by
  have := r.integral
  have := r.regularScheme
  have := r.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := Modification.contraction π
  have := contraction_unit π L
  let e := (cohomologyFunctor X 1).mapIso (asIso ((pullbackPushforwardAdjunction π).unit.app L.obj))
  have : Subsingleton (Cohomology ((pushforward π).obj ((pullback π).obj L.obj)) 1) :=
    @Equiv.subsingleton _ _ e.symm.addCommGroupIsoToAddEquiv.toEquiv van
  obtain ⟨ι, V, cov, triv⟩ := SheafOfModules.isInvertible_iff_exists_isOpenCover.mp L.property
  let I := {p : ι × X.affineOpens // p.2.val ≤ V p.1}
  let B := fun i : I ↦ i.val.2.val
  have basis : TopologicalSpace.Opens.IsBasis (Set.range B) := by
    apply TopologicalSpace.Opens.isBasis_iff_nbhd.mpr
    intro U x hx
    have m : x ∈ ⨆ i, V i := by rw [show iSup V = ⊤ from cov]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp m
    obtain ⟨A, ha, ma, le⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ U ⊓ V i from ⟨hx, hi⟩)
    exact ⟨A, ⟨⟨(i, ⟨A, ha⟩), le.trans inf_le_right⟩, rfl⟩, ma, le.trans inf_le_left⟩
  refine (edge_one_surjective π _ basis (fun i ↦ ?_)).subsingleton
  let U := π ⁻¹ᵁ B i
  have le : U ≤ π ⁻¹ᵁ V i.val.1 := fun _ h ↦ i.property h
  let g := π.resLE _ _ le
  let a := (restrictPullbackIso π _ _ le).app L.obj ≪≫
    (pullback g).mapIso (triv i.val.1).some.symm ≪≫ pullbackObjUnitIso g ≪≫
    (restrictUnitIso U.ι).symm
  have d := cohomologyOnOpensRangeIso U.ι ((pullback π).obj L.obj) 1
  have t := cohomologyOnOpensRangeIso U.ι (unit W) 1
  rw [Scheme.Opens.opensRange_ι] at d t
  let iso := d ≪≫ (cohomologyFunctor _ 1).mapIso a ≪≫ t.symm
  exact @Equiv.subsingleton _ _ iso.addCommGroupIsoToAddEquiv.toEquiv
    (regular_affine_h1 r π i.val.2.property)

open TauCeti.AlgebraicGeometry.LineBundleClass in
include r in
theorem negative_h1 {H : LineBundleClass X} (amp : H.IsAmple) :
    ∀ᶠ n : ℕ in atTop, ∀ L : InvertibleSheaf X, mk L = (H ^ n)⁻¹ →
      Subsingleton (Cohomology L.obj 1) := by
  obtain ⟨ω, can⟩ := CanonicalExistence.canonicalExists k r
  obtain ⟨K, hk⟩ := r.line_surjective (mk ω)
  obtain ⟨D, hd⟩ := r.line_surjective H
  filter_upwards [Serre.vanishing r amp (mk ω)] with n van L eq
  have rep : mk L = r.line (-(n • D)) := by
    rw [← zero_sub, r.line_sub, r.line_zero, one_div, r.line_nsmul, hd, eq]
  have := r.cohomologyBounds.finite L 1 (by decide)
  suffices r.middle (-(n • D)) = 0 by
    rwa [r.middle_eq L rep, Nat.cast_eq_zero, Module.finrank_zero_iff] at this
  rw [r.middle_dual can hk, sub_neg_eq_add]
  obtain ⟨M, e⟩ := mk_surjective (r.line (K + n • D))
  have := van M (by rw [e, r.line_add, r.line_nsmul, hd, hk])
  rw [r.middle_eq M e, Module.finrank_zero_of_subsingleton, Nat.cast_zero]

include r in
theorem uniform_regular_h1 {H : LineBundleClass X} (amp : H.IsAmple) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∀ {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z]
      (a : Z ⟶ X) [IsModification a] (M : InvertibleSheaf Z),
      LineBundleClass.mk M = LineBundleClass.pullback a (H ^ m)⁻¹ →
      Subsingleton (Cohomology M.obj 1) := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (negative_h1 r amp)
  refine ⟨n, ?_⟩
  intro m le Z _ _ a _ M eq
  obtain ⟨L, rep⟩ := LineBundleClass.mk_surjective (H ^ m)⁻¹
  rw [← rep, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff] at eq
  obtain ⟨e⟩ := eq
  exact @Equiv.subsingleton _ _ ((cohomologyFunctor _ 1).mapIso e).addCommGroupIsoToAddEquiv.toEquiv
    (regular_pull_h1 r a L (hn m le L rep))

end Surfaces.Eff
