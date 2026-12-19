/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Vanishing

/-! # Uniform degree bounds for cohomology on possibly singular integral curves -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.CurveBounds

universe u

variable (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsCurveOver k]

include k in
theorem high (Q : InvertibleSheaf Y) (zero : Subsingleton (Cohomology Q.obj 1)) :
    ∃ b : ℤ, ∀ L : InvertibleSheaf Y, b < L.eulerDegree k → Subsingleton (Cohomology L.obj 1) := by
  have dim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := Y) k
  have : RelativeDimensionLE 1 (Y ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr dim.le
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k (X := Y) dim.le
  refine ⟨Q.eulerDegree k - Scheme.Modules.eulerCharBelow k Y
    (InvertibleSheaf.trivial Y).obj 2, fun L big ↦ ?_⟩
  obtain ⟨M, eq⟩ := mk_surjective (mk L * (mk Q)⁻¹)
  have deg := congrArg (LineBundleClass.eulerDegree k) eq
  rw [eulerDegree_mk, eulerDegree_mul_of_isIntegral, eulerDegree_inv_of_isIntegral,
    eulerDegree_mk, eulerDegree_mk, InvertibleSheaf.eulerDegree_def k M,
    Scheme.Modules.eulerCharBelow_two] at deg
  have pos : 0 < Module.finrank k (Cohomology M.obj 0) := by omega
  rw [finrank_cohomology_zero_eq_finrank_globalSections] at pos
  have : Nontrivial Γ(M.obj, ⊤) := Module.nontrivial_of_finrank_pos pos
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ(M.obj, ⊤))
  obtain ⟨I, hI, rep⟩ := M.exists_isEffectiveCartier_of_ne_zero s hs
  have := hI.isFinite_subschemeι_comp (f := Y ↘ Spec (.of k))
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk (L.tensorProduct hI.toInvertibleSheaf) = mk Q by
    rw [mk_tensorProduct, rep, eq, mul_inv, inv_inv, mul_inv_cancel_left])
  let u := (L.tensorProductObjIso hI.toInvertibleSheaf).symm ≪≫ e
  let v : L.obj ⊗ I.sheaf ≅ Q.obj :=
    whiskerLeftIso L.obj (eqToIso hI.toInvertibleSheaf_obj.symm) ≪≫ u
  let w : L.obj ⊗ SheafOfModules.unit Y.ringCatSheaf ≅ L.obj :=
    eqToIso (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq Y.sheaf).symm) ≪≫ ρ_ L.obj
  let E := (InvertibleSheaf.toFixedRankOne Y).obj L
  have v₃ : Subsingleton (Cohomology (L.obj ⊗ I.pushforwardSubscheme) 1) := by
    have H := I.subsingleton_cohomology_one_tensor_pushforwardSubscheme k E
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj] at H
    exact H
  have : Subsingleton (Cohomology (L.obj ⊗ SheafOfModules.unit Y.ringCatSheaf) 1) :=
    subsingleton_cohomology_X₂ (I.shortExact_tensor_toPushforwardSubscheme L.obj) 1
    (cohomologyBaseLinearEquivOfIso k v 1).injective.subsingleton v₃
  exact (cohomologyBaseLinearEquivOfIso k w 1).surjective.subsingleton

theorem low (L : InvertibleSheaf Y) (neg : L.eulerDegree k < 0) :
    Subsingleton (Cohomology L.obj 0) := by
  have dim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := Y) k
  have : RelativeDimensionLE 1 (Y ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr dim.le
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k (X := Y) dim.le
  suffices Subsingleton Γ(L.obj, ⊤) from
    (cohomologyZeroBaseLinearEquiv k Y L.obj).injective.subsingleton
  exact subsingleton_of_forall_eq 0 fun s ↦ by
    by_contra ne
    exact neg.not_ge (L.eulerDegree_nonneg_of_ne_zero k s ne)

open RegularSurface

variable {k} {X : Scheme.{u}} [X.Over (Spec (.of k))]

include k in
theorem bound (h : RegularSurface k X) (t : CodimensionOnePoint X) :
    let _ := curveOver k t
    ∃ b : ℤ, ∀ L : InvertibleSheaf (prime t).subscheme,
      b < L.eulerDegree k → Subsingleton (Cohomology L.obj 1) := by
  intro over
  let C := (prime t).subscheme
  let j := (prime t).subschemeι
  have := h.prime_curve t
  have := Scheme.IsCurveOver.isNoetherian k C
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    (X := C) (h.curveDim t).le
  obtain ⟨a, amp⟩ := h.ample
  obtain ⟨_, _, M, _, s, hy, aff⟩ :=
    amp.exists_isAffineOpen_nonvanishingLocus (j (genericPoint C))
  let L := (InvertibleSheaf.pullback j).obj M
  have loc : ∃ u : Γ(L.obj, ⊤), L.obj.nonvanishingLocus u = j ⁻¹ᵁ M.obj.nonvanishingLocus s := by
    change _ ∈ Set.range (L.obj.nonvanishingLocus (U := ⊤))
    rw [range_nonvanishingLocus_eq_of_iso (eqToIso (InvertibleSheaf.pullback_obj_obj j M)) ⊤]
    exact ⟨_, Ample.locus j M.obj s aff⟩
  obtain ⟨u, hu⟩ := loc
  let V := L.obj.nonvanishingLocus u
  change V = _ at hu
  have hv : IsAffineOpen V := hu.symm ▸ aff.preimage j
  have hy' : genericPoint C ∈ V := hu.symm ▸ (show genericPoint C ∈ j ⁻¹ᵁ _ from hy)
  have fin := TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem
    (h.curveDim t).le V.isOpen.isClosed_compl (not_not.mpr hy')
  obtain ⟨_, _, f, _, hf⟩ := Coordinates.finite_map h
  obtain ⟨U, ha, hc, _⟩ := (j ≫ f).exists_isAffineOpen_superset_of_isAffineHom_isProjectiveOver k
    (W := ⊤) fin (Set.subset_univ _)
  have cov : U ⊔ V = ⊤ := top_unique fun x _ ↦ or_iff_not_imp_right.mpr fun hx ↦ hc hx
  let O := InvertibleSheaf.trivial C
  obtain ⟨n, hn⟩ := Ample.acyclic_twist O L u ha hv cov rfl k
  let e := O.tensorProductObjIso (Ample.power L n)
  exact high k _ (cohomologyBaseLinearEquivOfIso k e 1).injective.subsingleton

end Surfaces.Red.CurveBounds
