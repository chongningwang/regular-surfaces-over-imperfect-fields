/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Image
public import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

/-! # A nonempty effective Cartier divisor on an integral proper curve -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.CurveAmple

universe u


open Scheme.IdealSheafData

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k]

/-- Cut inside one affine chart. Its finite zero set is already closed in the curve. -/
theorem divisor : ∃ I : X.IdealSheafData, I.IsEffectiveCartier ∧
    (I.support : Set X).Nonempty ∧ genericPoint X ∉ I.support := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have dim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp fun h ↦ by
    have e := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr h
    exact zero_ne_one (e.symm.trans dim)
  obtain ⟨x, hx⟩ := exists_ne (genericPoint X)
  have cl := Scheme.isClosed_singleton_of_ne_genericPoint dim.le hx
  obtain ⟨_, ⟨W, hu, rfl⟩, xu, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U : X.Opens := W
  have : Nonempty U := ⟨⟨x, xu⟩⟩
  let Y := U.toScheme
  have : IsAffine Y := hu
  let y : Y := ⟨genericPoint X, Scheme.genericPoint_mem U⟩
  let V : X.Opens := ⟨{x}ᶜ, cl.isOpen_compl⟩
  have hy : y ∈ U.ι ⁻¹ᵁ V := hx.symm
  obtain ⟨a, le, mem⟩ := (isAffineOpen_top Y).exists_basicOpen_le
    (V := U.ι ⁻¹ᵁ V) ⟨y, hy⟩ (by trivial)
  have ne : a ≠ 0 := by
    change y ∈ Y.basicOpen a at mem
    intro z
    rw [z, Scheme.basicOpen_zero] at mem
    exact mem
  let J : Y.IdealSheafData := ofIdealTop (Ideal.span {a})
  have supp : (J.support : Set Y) = (Y.basicOpen a : Set Y)ᶜ := by
    rw [show J = ofIdealTop (Ideal.span {a}) from rfl, coe_support_ofIdealTop,
      Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
  let S : Set X := U.ι '' (J.support : Set Y)
  have ng : genericPoint X ∉ S := by
    rintro ⟨z, hz, e⟩
    have eq : z = y := U.ι.isOpenEmbedding.injective e
    rw [eq] at hz
    exact (show y ∉ (J.support : Set Y) by rw [supp]; exact fun h ↦ h mem) hz
  have fin : S.Finite := by
    have f : (J.support : Set Y).Finite := by
      have : TopologicalSpace.NoetherianSpace Y := U.ι.isOpenEmbedding.isEmbedding.noetherianSpace
      apply Scheme.finite_of_isClosed_of_genericPoint_notMem _ J.support.isClosed
      · rw [supp]
        have : Nonempty (Y.basicOpen a) := ⟨⟨y, mem⟩⟩
        exact fun h ↦ h (Scheme.genericPoint_mem _)
      · exact (U.ι.isOpenEmbedding.isEmbedding.topologicalKrullDim_le).trans dim.le
    exact f.image _
  have closed : IsClosed S := by
    simpa using fin.isClosed_biUnion (f := fun z ↦ {z}) fun z hz ↦
      Scheme.isClosed_singleton_of_ne_genericPoint dim.le (fun e ↦ ng (e ▸ hz))
  let I := J.map U.ι
  have eq : (I.support : Set X) = S := by
    rw [show I = J.map U.ι from rfl, support_map, TopologicalSpace.Closeds.coe_closure]
    exact closed.closure_eq
  refine ⟨I, ?_, eq.symm ▸ ?_, show genericPoint X ∉ (I.support : Set X) from eq.symm ▸ ng⟩
  · apply isEffectiveCartier_of_forall_exists_isOpenImmersion
    intro z
    by_cases m : z ∈ I.support
    · refine ⟨Y, U.ι, inferInstance, ?_, ?_⟩
      · obtain ⟨w, _, e⟩ := eq.le m
        exact ⟨w, e⟩
      rw [show I = J.map U.ι from rfl, comap_map_of_isOpenImmersion]
      exact (isEffectiveCartier_iff_exists_isOpenImmersion J).mpr fun w ↦
        ⟨Y, inferInstance, 𝟙 Y, inferInstance, ⟨w, rfl⟩, a, (IsRegular.of_ne_zero ne).left,
          comap_id J⟩
    · let T : X.Opens := I.support.compl
      refine ⟨_, T.ι, inferInstance, ⟨⟨z, m⟩, rfl⟩, ?_⟩
      rw [(comap_eq_top_iff _ _).mpr T.ι_preimage_self]
      exact isEffectiveCartier_top _
  · refine ⟨x, ⟨x, xu⟩, ?_, rfl⟩
    change (⟨x, xu⟩ : Y) ∈ (J.support : Set Y)
    rw [supp]
    exact fun h ↦ (show x ∈ V from le h) rfl

end Surfaces.Eff.CurveAmple
