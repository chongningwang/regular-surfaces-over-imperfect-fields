/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.OpenComparison

/-! # A common rational multiplier on the isomorphism locus

Compare two local sections at the generic point as in Red's LocalPullback.
The multiplier is independent of both the section and the prime. Taking the
least order on each side recovers the two coefficients.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open Surfaces.Red.Canonical Surfaces.Red.Modification

namespace Surfaces.Eff.OpenComparison

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
  [dx : ∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X))]
  [dy : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))]
  {D : SchemeWeilDivisor Y} {R : SchemeWeilDivisor X} (f : X ⟶ Y) [IsModification f]
  (a : Comparison D.sheaf ((pushforward f).obj R.sheaf) f.isoLocus)

noncomputable def image (U : Y.Opens) (h : U ≤ f.isoLocus) [Nonempty U] (s : Γ(D.sheaf, U)) :
    X.functionField :=
  value R.sheafι (f ⁻¹ᵁ U) (a.app U h s)

theorem image_res {U V : Y.Opens} [Nonempty U] [Nonempty V]
    (h : U ≤ f.isoLocus) (i : V ⟶ U) (s : Γ(D.sheaf, U)) :
    image f a V ((leOfHom i).trans h) (D.sheaf.presheaf.map i.op s) = image f a U h s := by
  unfold image
  rw [a.res U h V i]
  exact value_res _ (homOfLE (f.preimage_mono (leOfHom i))) _

theorem image_smul {U : Y.Opens} [Nonempty U] (h : U ≤ f.isoLocus)
    (r : Γ(Y, U)) (s : Γ(D.sheaf, U)) :
    image f a U h (r • s) =
      f.functionFieldMap.hom (Y.germToFunctionField U r) * image f a U h s := by
  unfold image
  rw [a.smul U h, pushforward_obj_smul, value_smul]
  exact congrArg (· * _) (ConcreteCategory.congr_hom
    (f.germToFunctionField_functionFieldMap U).symm r)

theorem multiplier {U : Y.Opens} [Nonempty U] (hu : U ≤ f.isoLocus)
    (s : Γ(D.sheaf, U)) (nz : value D.sheafι U s ≠ 0) :
    ∃ c : X.functionFieldˣ, ∀ (V : Y.Opens) (hv : V ≤ f.isoLocus) [Nonempty V]
      (t : Γ(D.sheaf, V)), image f a V hv t =
        f.functionFieldMap.hom (value D.sheafι V t) * c := by
  have ne : image f a U hu s ≠ 0 := by
    intro zero
    have eq : a.app U hu s = a.app U hu ((0 : Γ(Y, U)) • s) := by
      apply injective_value R (f ⁻¹ᵁ U)
      change image f a U hu s = image f a U hu ((0 : Γ(Y, U)) • s)
      rw [image_smul, zero, mul_zero]
    apply nz
    rw [(a.bij U hu).1 eq, zero_smul, map_zero]
  let c := image f a U hu s / f.functionFieldMap.hom (value D.sheafι U s)
  have nc : c ≠ 0 := div_ne_zero ne
    ((map_ne_zero_iff f.functionFieldMap.hom f.functionFieldMap.hom.injective).mpr nz)
  refine ⟨Units.mk0 c nc, fun V hv _ t ↦ ?_⟩
  let q := value D.sheafι V t / value D.sheafι U s
  obtain ⟨T, ht, b, hb⟩ := Y.presheaf.exists_germ_eq q
  let W := U ⊓ V ⊓ T
  have : Nonempty W :=
    ⟨⟨genericPoint Y, ⟨Scheme.genericPoint_mem U, Scheme.genericPoint_mem V⟩, ht⟩⟩
  let i := homOfLE (show W ≤ U from inf_le_left.trans inf_le_left)
  let j := homOfLE (show W ≤ V from inf_le_left.trans inf_le_right)
  let l := homOfLE (show W ≤ T from inf_le_right)
  let r := Y.presheaf.map l.op b
  have hr : Y.germToFunctionField W r = q :=
    (Y.presheaf.germ_res_apply l _ (Scheme.genericPoint_mem W) b).trans hb
  have eq : D.sheaf.presheaf.map j.op t = r • D.sheaf.presheaf.map i.op s := by
    apply injective_value D W
    rw [value_smul, hr, value_res, value_res]
    exact (div_mul_cancel₀ _ nz).symm
  rw [← image_res f a hv j, eq, image_smul, hr, image_res f a hu i, Units.val_mk0]
  unfold c q
  rw [map_div₀, div_mul_eq_mul_div, mul_div_assoc]

variable [IsNormalScheme Y]

omit dx dy [AlgebraicGeometry.IsNoetherian X] in
theorem strict_mem (j : CodimensionOnePoint Y) : (j : Y) ∈ f.isoLocus := by
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ j.property
  exact f.mem_isoLocus_iff.mpr (iso_near f (j : Y))

omit dx dy [AlgebraicGeometry.IsNoetherian X] in
/-- Shrink around the downstairs prime so the whole preimage lies in a
prescribed neighborhood of the strict transform. -/
theorem shrink (j : CodimensionOnePoint Y) (W : X.Opens) (hw : (strictPrime f j : X) ∈ W) :
    ∃ V : Y.Opens, V ≤ f.isoLocus ∧ (j : Y) ∈ V ∧ f ⁻¹ᵁ V ≤ W := by
  have hj := strict_mem f j
  let T : Y.Opens := ⟨(f '' (W : Set X)ᶜ)ᶜ, (f.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨f.isoLocus ⊓ T, inf_le_left, ⟨hj, ?_⟩, ?_⟩
  · rintro ⟨x, out, eq⟩
    have hx : x ∈ f ⁻¹ᵁ f.isoLocus := show f x ∈ f.isoLocus from eq.symm ▸ hj
    have hi : (strictPrime f j : X) ∈ f ⁻¹ᵁ f.isoLocus :=
      show f (strictPrime f j : X) ∈ f.isoLocus from (strictPrime_image f j).symm ▸ hj
    have e : (⟨x, hx⟩ : f ⁻¹ᵁ f.isoLocus) = ⟨_, hi⟩ := by
      apply (f ∣_ f.isoLocus).homeomorph.injective
      apply Subtype.ext
      exact (morphismRestrict_base_coe f f.isoLocus ⟨x, hx⟩).trans
        ((eq.trans (strictPrime_image f j).symm).trans
          (morphismRestrict_base_coe f f.isoLocus ⟨_, hi⟩).symm)
    have ex : x = (strictPrime f j : X) := congrArg Subtype.val e
    exact out (ex.symm ▸ hw)
  intro x hx
  by_contra out
  exact hx.2 ⟨x, out, rfl⟩

/-- A nonzero section attaining the least order upstairs descends on a
possibly smaller neighborhood of the prime downstairs. -/
theorem sharp_image (j : CodimensionOnePoint Y) :
    ∃ (V : Y.Opens) (h : V ≤ f.isoLocus) (m : (j : Y) ∈ V) (s : Γ(D.sheaf, V)),
      let _ : Nonempty V := ⟨⟨_, m⟩⟩
      image f a V h s ≠ 0 ∧ X.ord (image f a V h s) (strictPrime f j : X) =
        -R (strictPrime f j) := by
  let i := strictPrime f j
  obtain ⟨W, -, m, t, nz, ord⟩ := sharp R i (U := ⊤) (by trivial)
  obtain ⟨V, h, hj, le⟩ := shrink f j W m
  have : Nonempty W := ⟨⟨_, m⟩⟩
  have : Nonempty V := ⟨⟨_, hj⟩⟩
  obtain ⟨s, eq⟩ := (a.bij V h).2 (R.sheaf.presheaf.map (homOfLE le).op t)
  have val : image f a V h s = value R.sheafι W t := by
    unfold image
    rw [eq]
    exact value_res _ (homOfLE le) t
  refine ⟨V, h, hj, s, ?_⟩
  dsimp only
  rw [val]
  exact ⟨nz, ord⟩

include a in
/-- One principal correction matches all strict coefficients simultaneously. -/
theorem coefficients :
    ∃ c : X.functionFieldˣ, ∀ j, R (strictPrime f j) +
      X.ord (c : X.functionField) (strictPrime f j : X) = D j := by
  cases isEmpty_or_nonempty (CodimensionOnePoint Y) with
  | inl empty => exact ⟨1, fun j ↦ isEmptyElim j⟩
  | inr some =>
    obtain ⟨j₀⟩ := some
    obtain ⟨U, le, m, s, nz, -⟩ := sharp D j₀ (strict_mem f j₀)
    have : Nonempty U := ⟨⟨_, m⟩⟩
    obtain ⟨c, hc⟩ := multiplier f a le s nz
    refine ⟨c, fun j ↦ ?_⟩
    let i := strictPrime f j
    have hj := strict_mem f j
    have im : f (i : X) = (j : Y) := strictPrime_image f j
    have ord (z : Y.functionField) (ne : z ≠ 0) :
        X.ord (f.functionFieldMap.hom z * (c : X.functionField)) (i : X) =
          Y.ord z (j : Y) + X.ord (c : X.functionField) (i : X) := by
      have n := (map_ne_zero_iff f.functionFieldMap.hom f.functionFieldMap.hom.injective).mpr ne
      rw [Scheme.ord_mul n c.ne_zero, ord_over_iso f f.isoLocus
        (show f (i : X) ∈ f.isoLocus from im.symm ▸ hj), im]
    apply le_antisymm
    · obtain ⟨V, h, mem, t, nt, ht⟩ := sharp_image f a j
      have : Nonempty V := ⟨⟨_, mem⟩⟩
      have n : value D.sheafι V t ≠ 0 := by
        intro z
        exact nt (by rw [hc V h, z, map_zero, zero_mul])
      have low := ((divisor_value D V _).mp ⟨t, rfl⟩ j mem).resolve_left n
      rw [hc V h, ord _ n] at ht
      change R i + X.ord _ (i : X) ≤ _
      change _ + X.ord _ (i : X) = -R i at ht
      omega
    obtain ⟨V, h, mem, t, nt, ht⟩ := sharp D j hj
    have : Nonempty V := ⟨⟨_, mem⟩⟩
    have n : image f a V h t ≠ 0 := by
      rw [hc V h]
      exact mul_ne_zero
        ((map_ne_zero_iff f.functionFieldMap.hom f.functionFieldMap.hom.injective).mpr nt)
        c.ne_zero
    have hi : (i : X) ∈ f ⁻¹ᵁ V := show f (i : X) ∈ V from im.symm ▸ mem
    have low := ((divisor_value R (f ⁻¹ᵁ V) (image f a V h t)).mp
      ⟨a.app V h t, rfl⟩ i hi).resolve_left n
    rw [hc V h, ord _ nt, ht] at low
    change _ ≤ R i + X.ord _ (i : X)
    omega

end Surfaces.Eff.OpenComparison
