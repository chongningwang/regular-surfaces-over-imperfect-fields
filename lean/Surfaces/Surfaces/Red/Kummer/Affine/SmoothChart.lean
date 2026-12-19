/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Affine.ChowTwo

/-! # Square roots on a smooth affine chart -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  (dim : topologicalKrullDim X = 2)

private def smoothCycleEquiv (dim : topologicalKrullDim X = 2)
    (V : X.Opens) (aff : IsAffineOpen V) [Nonempty V]
    (sm : Smooth (V.ι ≫ (X ↘ Spec (.of k)))) :
    ChowGroup V 1 ≃+ Additive (CommRing.Pic Γ(V.toScheme, ⊤)) := by
  have : IsAffine V.toScheme := aff
  have := IsRegular.of_smooth (V.ι ≫ (X ↘ Spec (.of k)))
  have := isIntegral_of_isOpenImmersion V.ι
  have := isNoetherian_of_finiteType V.ι
  let : V.toScheme.Over (Spec (.of k)) := ⟨V.ι ≫ (X ↘ Spec (.of k))⟩
  have : LocallyOfFiniteType (V.toScheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ (X ↘ Spec (.of k))))
  have dv : topologicalKrullDim V.toScheme = 2 :=
    (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
      (X ↘ Spec (.of k)) V.ι.isOpenEmbedding).trans dim
  have : ∀ x : V.toScheme, UniqueFactorizationMonoid (V.toScheme.presheaf.stalk x) := by
    intro x
    apply IsRegular.uniqueFactorizationMonoid_stalk
    have hx := TauCeti.coheight_le_topologicalKrullDim x
    rw [dv] at hx
    exact WithBot.coe_le_coe.mp hx
  exact affineCycleEquiv k dv

include dim in
/-- Finiteness can be tested on any one smooth affine chart. -/
theorem finite_picard_iff_smooth [IsNormalScheme X] (odd : OddCartier X)
    (V : X.Opens) (aff : IsAffineOpen V) [Nonempty V]
    (sm : Smooth (V.ι ≫ (X ↘ Spec (.of k)))) :
    Finite (LineBundleClass X ⧸ (powMonoidHom (α := LineBundleClass X) 2).range) ↔
      Finite (CommRing.Pic Γ(V.toScheme, ⊤) ⧸
        (powMonoidHom (α := CommRing.Pic Γ(V.toScheme, ⊤)) 2).range) := by
  let e := smoothCycleEquiv k dim V aff sm
  rw [finite_picard_iff_chow k dim V.ι odd, ← finiteDoubles_iff, finite_squares_iff]
  exact ⟨fun h ↦ h.map (f := e.toAddMonoidHom) e.surjective,
    fun h ↦ h.map (f := e.symm.toAddMonoidHom) e.symm.surjective⟩

include k dim in
theorem chow_half_iff_picard (V : X.Opens) (aff : IsAffineOpen V) [Nonempty V]
    (sm : Smooth (V.ι ≫ (X ↘ Spec (.of k)))) :
    (∀ a : ChowGroup V 1, ∃ b, a = 2 • b) ↔
      ∀ a : CommRing.Pic Γ(V.toScheme, ⊤), ∃ b, a = b ^ 2 := by
  let e := smoothCycleEquiv k dim V aff sm
  constructor
  · intro half a
    obtain ⟨b, hb⟩ := half (e.symm (Additive.ofMul a))
    have eq := congrArg e hb
    rw [e.apply_symm_apply, map_nsmul] at eq
    exact ⟨(e b).toMul, congrArg Additive.toMul eq⟩
  · intro half a
    obtain ⟨b, hb⟩ := half (e a).toMul
    refine ⟨e.symm (Additive.ofMul b), e.injective ?_⟩
    rw [map_nsmul, e.apply_symm_apply]
    exact congrArg Additive.ofMul hb

/-- The chart can be chosen in the smooth locus. The square roots here are
ordinary invertible modules over its coordinate ring. -/
theorem divisibleOpen_iff_smooth_chart [PerfectField k] (odd : OddCartier X) :
    HasDivisibleOpen k dim ↔ ∃ V : X.Opens, IsAffineOpen V ∧ Nonempty V ∧
      Smooth (V.ι ≫ (X ↘ Spec (.of k))) ∧
      ∀ a : CommRing.Pic Γ(V.toScheme, ⊤), ∃ b, a = b ^ 2 := by
  rw [divisibleOpen_iff_chow k dim odd]
  constructor
  · rintro ⟨U, _, ne, half⟩
    let f := X ↘ Spec (.of k)
    have mem : genericPoint X ∈ U ⊓ f.smoothLocus :=
      ⟨Scheme.genericPoint_mem U, f.genericPoint_mem_smoothLocus_of_perfectField⟩
    obtain ⟨_, ⟨V, aff, rfl⟩, hx, le⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      mem (U ⊓ f.smoothLocus).isOpen
    let W : X.Opens := V
    have sub : W ≤ U ⊓ f.smoothLocus := le
    have nonempty : Nonempty W := ⟨⟨_, hx⟩⟩
    have sm : Smooth (W.ι ≫ f) := by
      rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
      exact top_unique fun x _ ↦ (sub x.property).2
    refine ⟨W, aff, nonempty, sm, (chow_half_iff_picard k dim W aff sm).mp ?_⟩
    let j := X.homOfLE (show W ≤ U from sub.trans inf_le_left)
    let : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ f⟩
    have : LocallyOfFiniteType (U.toScheme ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (U.ι ≫ f))
    intro a
    obtain ⟨b, rfl⟩ := ChowGroup.restrict_surjective k j a
    obtain ⟨c, rfl⟩ := half b
    exact ⟨_, map_nsmul _ 2 c⟩
  · rintro ⟨V, aff, ne, sm, half⟩
    exact ⟨V, aff, ne, (chow_half_iff_picard k dim V aff sm).mpr half⟩

end Surfaces.Red.Kummer
