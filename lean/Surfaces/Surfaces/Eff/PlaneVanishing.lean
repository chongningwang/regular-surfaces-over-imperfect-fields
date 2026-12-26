/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalProjection
public import Surfaces.Red.Duality.SurfaceTrace

/-! # Vanishing on the projective plane and its proper closed subschemes -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Surfaces.Red Scheme.Modules TauCeti.SymmetricAlgebra

namespace Surfaces.Eff.CanonicalExistence

universe u

variable (k : Type u) [Field k]

theorem plane_proper : IsProper (plane k ↘ Spec (.of k)) := by
  unfold plane grading Coordinates.grading
  rw [over_eq_projToSpec]
  infer_instance

theorem plane_bound (x : plane k) : Order.coheight x ≤ 2 := by
  have d := topologicalKrullDim_proj_add_one_le_finrank (M := Index.{u} → k) k
  have e := (add_le_add (TauCeti.coheight_le_topologicalKrullDim x) le_rfl).trans d
  rw [Module.finrank_pi] at e
  have h : Order.coheight x + 1 ≤ 2 + 1 := by
    have r : (Order.coheight x : WithBot ℕ∞) + 1 ≤ 3 := by simpa [Index] using e
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_add, WithBot.coe_add, WithBot.coe_one, WithBot.coe_ofNat]
    norm_num at *
    exact r
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h

theorem plane_two (U : (plane k).Opens) [Nonempty U] :
    ∃ V W : (plane k).Opens, IsAffineOpen V ∧ IsAffineOpen W ∧ U ⊔ V ⊔ W = ⊤ := by
  have pos (x : plane k) (hx : x ∉ U) : 1 ≤ Order.coheight x := by
    rw [Order.one_le_iff_pos, Order.coheight_pos,
      TauCeti.AlgebraicGeometry.Scheme.isMax_iff_eq_genericPoint]
    obtain ⟨u⟩ := ‹Nonempty U›
    rintro rfl
    exact hx ((genericPoint_specializes u.val).mem_open U.isOpen u.property)
  obtain ⟨m, hm, a, ha, ba⟩ := cut (J := Index.{u}) (k := k) (𝟙 (plane k)) U 1 pos
  obtain ⟨n, hn, b, hb, bb⟩ := cut (J := Index.{u}) (k := k) (𝟙 (plane k)) _ _ ba
  exact ⟨_, _, Proj.isAffineOpen_basicOpen _ _ ha hm, Proj.isAffineOpen_basicOpen _ _ hb hn,
    top_unique fun x _ ↦ by_contra fun bad ↦
      (by norm_num : ¬ (1 : ℕ∞) + 1 + 1 ≤ 2) ((bb x bad).trans (plane_bound k x))⟩

theorem plane_vanish_three (M : (plane k).Modules) [M.IsQuasicoherent] :
    Subsingleton (Cohomology M 3) := by
  have := plane_proper k
  have := Scheme.IsSeparated.of_isSeparated (plane k ↘ Spec (.of k))
  exact subsingleton_cohomology_of_isAffineOpen_of_card_le M
    (s := Finset.univ) Finset.univ_nonempty (patch k) (fun i _ ↦ affine k i)
    (by simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_pos] using covers k)
    3 (by simp [Index])

theorem plane_restriction (W : InvertibleSheaf (plane k)) (I : (plane k).IdealSheafData)
    (ne : I.support ≠ ⊤) :
    Subsingleton (Cohomology (W.obj ⊗ I.pushforwardSubscheme) 2) := by
  have := plane_proper k
  let _ : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ plane k ↘ Spec (.of k)⟩
  have : IsProper (I.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (I.subschemeι ≫ plane k ↘ Spec (.of k)))
  have : Nonempty I.support.compl := by
    by_contra empty
    exact ne (top_unique fun x _ ↦ by_contra fun a ↦ empty ⟨⟨x, a⟩⟩)
  obtain ⟨U, V, hu, hv, cov⟩ := plane_two k I.support.compl
  have cover : I.subschemeι ⁻¹ᵁ U ⊔ I.subschemeι ⁻¹ᵁ V = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    have mem : I.subschemeι x ∈ I.support := by
      rw [← SetLike.mem_coe, ← I.range_subschemeι]
      exact Set.mem_range_self _
    rcases cov.ge (show I.subschemeι x ∈ ⊤ from trivial) with (bad | a) | a
    · exact (bad mem).elim
    · exact Or.inl a
    · exact Or.inr a
  let E := (InvertibleSheaf.toFixedRankOne (plane k)).obj W
  have e : E.obj.obj = W.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  let P := (FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E.obj
  have : Subsingleton (Cohomology P.obj 2) :=
    subsingleton_cohomology_of_two_le_of_isSeparated (R := k)
      ⟨_, _, hu.preimage _, hv.preimage _, cover⟩ P.obj 2 le_rfl
  rw [← e]
  exact ((cohomologyBaseLinearEquivOfIso k (I.tensorPushforwardSubschemeIso E.obj) 2).trans
    (I.subschemeι.cohomologyPushforwardBaseLinearEquiv k P.obj 2)).injective.subsingleton

theorem plane_onto {M N : (plane k).Modules} [M.IsFinitePresentation] [N.IsFinitePresentation]
    (q : M ⟶ N) [Epi q] : Function.Surjective (cohomologyMap q 2) := by
  have : (ShortComplex.kernelSequence q).X₁.IsQuasicoherent := isQuasicoherent_kernel q
  have : Epi (ShortComplex.kernelSequence q).g := ‹Epi q›
  exact cohomologyMap_surjective (S := ShortComplex.kernelSequence q)
    (.mk' (ShortComplex.kernelSequence_exact q) inferInstance inferInstance) 2 3 rfl
    (plane_vanish_three k _)

end Surfaces.Eff.CanonicalExistence
