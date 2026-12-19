/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Affine.BoundaryCurves
public import Surfaces.Red.Kummer.Affine.Doubles
public import Surfaces.Red.Kummer.Etale.Brauer
public import Surfaces.Red.Kummer.Etale.Surface

/-! # Detecting finiteness of the Kummer image on an affine open -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

theorem finite_squares_iff {G : Type*} [CommGroup G] :
    Finite (G ⧸ (powMonoidHom (α := G) 2).range) ↔ FiniteDoubles (Additive G) := by
  constructor
  · intro fin
    obtain ⟨s, hs, rep⟩ := power_representatives 2 fin
    refine ⟨Additive.ofMul '' s, hs.image _, fun x ↦ ?_⟩
    obtain ⟨a, ha, y, eq⟩ := rep x.toMul
    exact ⟨_, ⟨a, ha, rfl⟩, Additive.ofMul y, congrArg Additive.ofMul eq⟩
  · rintro ⟨s, hs, rep⟩
    have := hs.to_subtype
    let H := (powMonoidHom (α := G) 2).range
    apply Finite.of_surjective (fun a : s ↦ (a.val.toMul : G ⧸ H))
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, ha, y, e⟩ := rep (Additive.ofMul x)
    refine ⟨⟨a, ha⟩, QuotientGroup.eq.mpr (MonoidHom.mem_range.mpr ⟨y.toMul, ?_⟩)⟩
    change y.toMul ^ 2 = a.toMul⁻¹ * x
    have eq : x = a.toMul * y.toMul ^ 2 := congrArg Additive.toMul e
    rw [eq, inv_mul_cancel_left]

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  (dim : topologicalKrullDim X = 2)

include dim in
/-- Finitely many curve classes vanish simultaneously after shrinking to an affine open. -/
theorem exists_affine_zero {s : Set (ChowGroup X 1)} (hs : s.Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ Nonempty U ∧
      ∀ a ∈ s, ChowGroup.restrict k U.ι a = 0 := by
  choose c hc using (cycleClass_surjective (X := X) (k := 1))
  let supp := fun a ↦ (c a).val.support
  let bad := ⋃ a ∈ s, supp a
  have fin : bad.Finite := hs.biUnion fun a _ ↦ Function.locallyFinsupp.finite_support _
  let Z := ⋃ x ∈ bad, closure {x}
  have closed : IsClosed Z := fin.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have good : genericPoint X ∈ Zᶜ := by
    intro mem
    obtain ⟨x, hx, h⟩ := Set.mem_iUnion₂.mp mem
    obtain ⟨a, _, ha⟩ := Set.mem_iUnion₂.mp hx
    have eq := ((specializes_iff_mem_closure.mpr h).antisymm (genericPoint_specializes x)).eq
    obtain ⟨n, hn, one⟩ := mem_pointsOfDimension.mp
      (mem_cyclesOfDimension_iff.mp (c a).property ha)
    have hd := TauCeti.height_eq_topologicalKrullDim_closure_singleton x
    rw [hn, eq, (genericPoint_spec X).def,
      (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq, dim] at hd
    have : n = 1 := by omega
    subst n
    exact absurd hd (by decide)
  obtain ⟨_, ⟨U, hu, rfl⟩, hx, le⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open good closed.isOpen_compl
  refine ⟨U, hu, ⟨⟨_, hx⟩⟩, fun a ha ↦ ?_⟩
  rw [← hc a, ChowGroup.restrict_cycleClass, ← map_zero cycleClass]
  apply congrArg cycleClass
  rw [cyclesRestrict_eq_zero_iff, Scheme.Opens.range_ι U]
  intro x hx h
  exact le h (Set.mem_iUnion₂.mpr ⟨x, Set.mem_iUnion₂.mpr ⟨a, ha, hx⟩,
    subset_closure (Set.mem_singleton x)⟩)

/-- Divisibility in the image requires a half that also comes from the surface. -/
@[expose] def HasDivisibleOpen (dim : topologicalKrullDim X = 2) : Prop :=
  ∃ U : X.Opens, IsAffineOpen U ∧ Nonempty U ∧
    ∀ x, ∃ y, restrictedCycle k dim U.ι x = 2 • restrictedCycle k dim U.ι y

variable [IsNormalScheme X]

theorem finite_picard_iff_restricted {U : Scheme.{u}} [IsLocallyNoetherian U] [Nonempty U]
    (j : U ⟶ X) [IsOpenImmersion j] :
    Finite (LineBundleClass X ⧸ (powMonoidHom (α := LineBundleClass X) 2).range) ↔
      FiniteDoubles (restrictedCycle k dim j).range :=
  finite_squares_iff.trans (finiteDoubles_iff_range _ (restrictedCycle_kernel_finite k dim j))

theorem finite_image_iff_restricted (two : IsUnit (2 : Γ(X, ⊤)))
    {U : Scheme.{u}} [IsLocallyNoetherian U] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j] :
    Finite (boundary X two).range ↔ Finite (ModN (restrictedCycle k dim j).range 2) :=
  (boundaryRange X two (etalePicard X)).finite_iff.symm.trans
    ((finite_picard_iff_restricted k dim j).trans finiteDoubles_iff)

/-- Shrink away the supports of finitely many representatives. In the reverse direction
the finitely generated boundary kernel supplies all representatives. -/
theorem finite_picard_iff_divisibleOpen :
    Finite (LineBundleClass X ⧸ (powMonoidHom (α := LineBundleClass X) 2).range) ↔
      HasDivisibleOpen k dim := by
  constructor
  · intro fin
    obtain ⟨s, hs, rep⟩ := finite_squares_iff.mp fin
    obtain ⟨U, hu, ne, vanish⟩ := exists_affine_zero k dim (hs.image (picardCycle k dim))
    refine ⟨U, hu, ne, fun x ↦ ?_⟩
    obtain ⟨a, ha, y, rfl⟩ := rep x
    have zero : restrictedCycle k dim U.ι a = 0 := by
      rw [restrictedCycle_apply]
      exact vanish _ ⟨a, ha, rfl⟩
    exact ⟨y, by rw [map_add, zero, zero_add, map_nsmul]⟩
  · rintro ⟨U, _, ne, half⟩
    apply (finite_picard_iff_restricted k dim U.ι).mpr
    refine ⟨{0}, Set.finite_singleton _, ?_⟩
    rintro ⟨_, x, rfl⟩
    obtain ⟨y, hy⟩ := half x
    refine ⟨0, rfl, (restrictedCycle k dim U.ι).rangeRestrict y, ?_⟩
    rw [zero_add]
    exact Subtype.ext hy

theorem finite_image_iff_divisibleOpen (two : IsUnit (2 : Γ(X, ⊤))) :
    Finite (boundary X two).range ↔ HasDivisibleOpen k dim :=
  (boundaryRange X two (etalePicard X)).finite_iff.symm.trans
    (finite_picard_iff_divisibleOpen k dim)

end Surfaces.Red.Kummer
