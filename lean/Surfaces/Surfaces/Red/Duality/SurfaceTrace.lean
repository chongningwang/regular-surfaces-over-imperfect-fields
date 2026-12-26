/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.TopTrace
public import Surfaces.Red.Duality.Cover
public import TauCeti.AlgebraicGeometry.Cohomology.FiniteCover
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image

/-! # Constructing the surface trace from Serre ranks -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : RegularSurface k X)

theorem two_more_of_finite [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (dim : topologicalKrullDim X = 2) {J : Type u} [Finite J]
    (f : X ⟶ Coordinates.space k J) [IsFinite f]
    (U : X.Opens) [Nonempty U] :
    ∃ V W : X.Opens, IsAffineOpen V ∧ IsAffineOpen W ∧ U ⊔ V ⊔ W = ⊤ := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let : Fintype J := Fintype.ofFinite J
  have bound (x : X) : Order.coheight x ≤ 2 := by
    have hx := TauCeti.coheight_le_topologicalKrullDim x
    rw [dim] at hx
    exact WithBot.coe_le_coe.mp hx
  have fin := (CodimensionOnePoint.finite_setOfPred_notMem U).image Subtype.val
  obtain ⟨V, hv, mem, _⟩ := f.exists_isAffineOpen_superset_of_isAffineHom_isProjectiveOver k
    (W := ⊤) fin (Set.subset_univ _)
  have closed (x : X) (hx : x ∉ U ⊔ V) : IsClosed {x} := by
    have hu : x ∉ U := fun b ↦ hx (Or.inl b)
    have pos : 0 < Order.coheight x := by
      rw [Order.coheight_pos, TauCeti.AlgebraicGeometry.Scheme.isMax_iff_eq_genericPoint]
      obtain ⟨u⟩ := ‹Nonempty U›
      rintro rfl
      exact hu ((genericPoint_specializes u.val).mem_open U.isOpen u.property)
    have ne : Order.coheight x ≠ 1 := fun e ↦ hx (Or.inr (mem ⟨⟨x, e⟩, hu, rfl⟩))
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm (fun y hy ↦ ?_) subset_closure
    have le : y ≤ x := specializes_iff_mem_closure.mpr hy
    by_contra bad
    have strict : y < x := lt_of_le_not_ge le fun hxy ↦
      bad (Specializes.antisymm (Scheme.le_iff_specializes.mp hxy)
        (Scheme.le_iff_specializes.mp le)).eq
    have small : Order.coheight x + 1 ≤ 1 + 1 :=
      (Order.coheight_add_one_le strict).trans ((bound y).trans (by norm_num))
    exact ne (le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp small)
      (Order.one_le_iff_pos.mpr pos))
  have finite : ((↑(U ⊔ V) : Set X)ᶜ).Finite := by
    obtain ⟨T, ft, cl, ir, eq⟩ :=
      TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
        (U ⊔ V).isOpen.isClosed_compl
    rw [eq]
    apply ft.sUnion
    intro Z hz
    have e : closure {(ir Z hz).genericPoint} = Z :=
      (ir Z hz).isGenericPoint_genericPoint_closure.trans (cl Z hz).closure_eq
    have m : (ir Z hz).genericPoint ∈ Z := by
      exact e.le (subset_closure rfl)
    have n := closed _ (show (ir Z hz).genericPoint ∉ U ⊔ V from
      (Set.subset_sUnion_of_mem hz m : _ ∈ ⋃₀ T) |> fun a ↦ eq.ge a)
    rw [n.closure_eq] at e
    exact e ▸ Set.finite_singleton _
  obtain ⟨W, hw, rest, _⟩ := f.exists_isAffineOpen_superset_of_isAffineHom_isProjectiveOver k
    (W := ⊤) finite (Set.subset_univ _)
  exact ⟨V, W, hv, hw, top_unique fun x _ ↦ or_iff_not_imp_left.mpr fun hx ↦ rest hx⟩

include h

/-- Two affine opens suffice to cover the complement of any nonempty open. -/
theorem two_more (U : X.Opens) [Nonempty U] :
    ∃ V W : X.Opens, IsAffineOpen V ∧ IsAffineOpen W ∧ U ⊔ V ⊔ W = ⊤ := by
  have := h.integral
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨_, _, f, _, hf⟩ := Coordinates.finite_map h
  exact two_more_of_finite h.dimension f U

theorem vanish_three (M : X.Modules) [M.IsQuasicoherent] :
    Subsingleton (Cohomology M 3) := by
  have := h.proper
  have := h.integral
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  obtain ⟨U, hu, hx⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint X)) isOpen_univ
  obtain ⟨U, aff, rfl⟩ := hu
  have : Nonempty U := ⟨⟨_, hx.1⟩⟩
  obtain ⟨V, W, hv, hw, cov⟩ := h.two_more U
  refine subsingleton_cohomology_of_isAffineOpen_of_card_le M
    (s := (Finset.univ : Finset (Fin 3))) Finset.univ_nonempty ![U, V, W] ?_ ?_ 3 (by simp)
  · intro i _
    fin_cases i
    · exact aff
    · exact hv
    · exact hw
  · rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from rfl,
      Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]
    exact (sup_assoc U V W).symm.trans cov

theorem vanish_restriction (W : InvertibleSheaf X) (I : X.IdealSheafData) (ne : I.support ≠ ⊤) :
    Subsingleton (Cohomology (W.obj ⊗ I.pushforwardSubscheme) 2) := by
  have := h.proper
  let _ : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ X ↘ Spec (.of k)⟩
  have : IsProper (I.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (I.subschemeι ≫ X ↘ Spec (.of k)))
  have : Nonempty I.support.compl := by
    by_contra empty
    exact ne (top_unique fun x _ ↦ by_contra fun a ↦ empty ⟨⟨x, a⟩⟩)
  obtain ⟨U, V, hu, hv, cov⟩ := h.two_more I.support.compl
  have cover : I.subschemeι ⁻¹ᵁ U ⊔ I.subschemeι ⁻¹ᵁ V = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    have mem : I.subschemeι x ∈ I.support := by
      rw [← SetLike.mem_coe, ← I.range_subschemeι]
      exact Set.mem_range_self _
    rcases cov.ge (show I.subschemeι x ∈ ⊤ from trivial) with (bad | a) | a
    · exact (bad mem).elim
    · exact Or.inl a
    · exact Or.inr a
  let E := (InvertibleSheaf.toFixedRankOne X).obj W
  have e : E.obj.obj = W.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  let P := (FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E.obj
  have : Subsingleton (Cohomology P.obj 2) :=
    subsingleton_cohomology_of_two_le_of_isSeparated (R := k)
      ⟨_, _, hu.preimage _, hv.preimage _, cover⟩ P.obj 2 le_rfl
  rw [← e]
  exact ((cohomologyBaseLinearEquivOfIso k (I.tensorPushforwardSubschemeIso E.obj) 2).trans
    (I.subschemeι.cohomologyPushforwardBaseLinearEquiv k P.obj 2)).injective.subsingleton

/-- Serre ranks on invertible sheaves give a single trace representing top
cohomology on all coherent sheaves. -/
theorem trace_of_ranks (W : InvertibleSheaf X) (dual : SerreRanks k (LineBundleClass.mk W)) :
    TraceDuality k X 2 W.obj := by
  have := h.proper
  have := h.integral
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have one := dual W (InvertibleSheaf.trivial X) (by rw [mk_trivial, mul_one]) 2 le_rfl
  rw [Nat.sub_self, finrank_cohomology_zero_trivial_eq_one_of_surjective k h.constants.2] at one
  have := h.coherent_finite W.obj 2
  have : Nontrivial (Module.Dual k (Cohomology W.obj 2)) :=
    Module.finrank_pos_iff.mp (by rw [Subspace.dual_finrank_eq, one]; decide)
  obtain ⟨tr, ne⟩ := exists_ne (0 : Module.Dual k (Cohomology W.obj 2))
  obtain ⟨a, amp⟩ := h.ample
  refine TopTrace.of_lines tr amp (fun L ↦ ?_) ?_
  · let M := W.tensorProduct L.dual
    have eq : LineBundleClass.mk L * LineBundleClass.mk M = LineBundleClass.mk W := by
      rw [mk_tensorProduct, ← inv_mk, mul_comm (LineBundleClass.mk W), mul_inv_cancel_left]
    have := h.coherent_finite L.obj 2
    have := h.coherent_finite M.obj 0
    exact TopTrace.perfect_line L M W tr ne eq
      (TopTrace.surjective k L W (fun I _ ↦ h.vanish_restriction W I)) (dual L M eq 2 le_rfl)
  · intro M N _ _ q _
    have : (ShortComplex.kernelSequence q).X₁.IsQuasicoherent := isQuasicoherent_kernel q
    have : Epi (ShortComplex.kernelSequence q).g := ‹Epi q›
    exact cohomologyMap_surjective (S := ShortComplex.kernelSequence q)
      (.mk' (ShortComplex.kernelSequence_exact q) inferInstance inferInstance) 2 3 rfl
      (h.vanish_three _)

end Surfaces.Red.RegularSurface
