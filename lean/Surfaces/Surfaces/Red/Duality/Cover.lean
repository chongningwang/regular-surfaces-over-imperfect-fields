/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Powers
public import Surfaces.Red.Duality.Coordinates
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite

/-! # Transition functions and projective coordinates of a generating family -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules TauCeti.SymmetricAlgebra

namespace Surfaces.Red.Coordinates

universe u

variable {X : Scheme.{u}} {ι : Type u}

set_option backward.isDefEq.respectTransparency false in
theorem restrict_top {U V : X.Opens} (h : V ≤ U) (z : Γ(X, U)) :
    (X.homOfLE h).appTop (U.topIso.inv z) =
      V.topIso.inv (X.presheaf.map (homOfLE h).op z) := by
  rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  congr 2

/-- The ratios of sections on standard opens satisfy the transition rule. -/
structure Ratios (U : ι → X.Opens) where
  r : ∀ i, ι → Γ(X, U i)
  diag : ∀ i, r i i = 1
  locus : ∀ i j, X.basicOpen (r i j) = U i ⊓ U j
  cocycle : ∀ (i j l : ι) (W : X.Opens) (a : W ≤ U i) (b : W ≤ U j),
    X.presheaf.map (homOfLE a).op (r i l) =
      X.presheaf.map (homOfLE a).op (r i j) * X.presheaf.map (homOfLE b).op (r j l)

theorem ratios (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤)) :
    Nonempty (Ratios (fun i ↦ L.obj.nonvanishingLocus (s i))) := by
  let U := fun i ↦ L.obj.nonvanishingLocus (s i)
  let t (V : X.Opens) (i : ι) := L.obj.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (s i)
  have gen (i : ι) (V : X.Opens) (a : V ≤ U i) : V ≤ L.obj.nonvanishingLocus (t V i) := by
    unfold t
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl a
  choose r hr using fun i j ↦ surjective_smul_of_le_nonvanishingLocus
    (gen i (U i) le_rfl) (t (U i) j)
  have res (i j : ι) (V : X.Opens) (a : V ≤ U i) :
      X.presheaf.map (homOfLE a).op (r i j) • t V i = t V j := by
    have eq := congrArg (L.obj.presheaf.map (homOfLE a).op) (hr i j)
    simpa only [t, map_smul, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp] using eq
  refine ⟨r, fun i ↦ ?_, fun i j ↦ ?_, fun i j l W a b ↦ ?_⟩
  · apply injective_smul_of_le_nonvanishingLocus (gen i _ le_rfl)
    exact (hr i i).trans (one_smul _ _).symm
  · exact basicOpen_eq_inf_nonvanishingLocus (homOfLE le_top) (s j) (gen i _ le_rfl) (hr i j)
  · apply injective_smul_of_le_nonvanishingLocus (gen i W a)
    dsimp only
    rw [res, mul_comm, mul_smul, res, res]

variable {U : ι → X.Opens} (R : Ratios U)

theorem Ratios.transition (i j : ι) (W : X.Opens) (a : W ≤ U i) (b : W ≤ U j) :
    ∃ c : Γ(W, ⊤)ˣ, ∀ l,
      (X.homOfLE b).appTop ((U j).topIso.inv (R.r j l)) =
        c * (X.homOfLE a).appTop ((U i).topIso.inv (R.r i l)) := by
  have h := R.cocycle j i j W b a
  rw [R.diag, map_one] at h
  let d := Units.mkOfMulEqOne _ _ h.symm
  refine ⟨Units.map W.topIso.inv.hom.toMonoidHom d, fun l ↦ ?_⟩
  rw [restrict_top, restrict_top, R.cocycle j i l W b a, map_mul]
  rfl

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Finite ι]

set_option backward.isDefEq.respectTransparency false in
include R in
/-- The morphism associated to a generating family pulls each standard
affine chart back to the nonvanishing locus of the corresponding section. -/
theorem Ratios.charts [Fintype ι] (cover : iSup U = ⊤) :
    ∃ f : X ⟶ space k ι, f.IsOver (Spec (.of k)) ∧
      ∀ j, f ⁻¹ᵁ Proj.basicOpen (grading k ι) (coord k j) = U j := by
  let π := X ↘ Spec (.of k)
  choose F coeff vals using fun i ↦ eval ((U i).ι ≫ π) (fun j ↦ (U i).topIso.inv (R.r i j))
  have unit (i : ι) := irrelevant i
    (show F i (coord k i) = 1 by rw [vals, R.diag, map_one])
  let φ (i : ι) := Proj.fromOfGlobalSections (grading k ι) (F i) (unit i)
  have comp (i j : ι) : pullback.fst (U i).ι (U j).ι ≫ φ i =
      pullback.snd _ _ ≫ φ j := by
    let W := U i ⊓ U j
    let p := X.homOfLE (show W ≤ U i from inf_le_left)
    let q := X.homOfLE (show W ≤ U j from inf_le_right)
    rw [← cancel_epi (isPullback_opens_inf (U i) (U j)).isoPullback.hom,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    have base : p ≫ (U i).ι ≫ π = q ≫ (U j).ι ≫ π := by simp [p, q]
    have hc (a : k) : (p.appTop.hom.comp (F i)) (algebraMap k _ a) =
        (q.appTop.hom.comp (F j)) (algebraMap k _ a) := by
      rw [RingHom.comp_apply, RingHom.comp_apply, coeff, coeff]
      exact congr($(show scalars ((U i).ι ≫ π) ≫ p.appTop =
        scalars ((U j).ι ≫ π) ≫ q.appTop by
          simp only [scalars, Category.assoc, ← Scheme.Hom.comp_appTop, base]) a)
    obtain ⟨c, hc'⟩ := R.transition i j W inf_le_left inf_le_right
    have hs := scale _ _ hc c.val (fun l ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, vals, vals]
      exact hc' l)
    unfold φ
    rw [Proj.fromOfGlobalSections_naturality, Proj.fromOfGlobalSections_naturality]
    exact (TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling _
      _ _ c hs _).symm
  let C := X.openCoverOfIsOpenCover U (TopologicalSpace.IsOpenCover.mk cover)
  let f := C.glueMorphisms φ comp
  have res (i : ι) : (U i).ι ≫ f = φ i := C.ι_glueMorphisms φ comp i
  refine ⟨f, ⟨C.hom_ext _ _ fun i ↦ ?_⟩, ?_⟩
  · change (U i).ι ≫ f ≫ _ = _
    rw [← Category.assoc, res]
    exact over _ _ (coeff i) (unit i)
  have pre (j : ι) : f ⁻¹ᵁ Proj.basicOpen (grading k ι) (coord k j) = U j := by
    ext x
    obtain ⟨i, y, rfl⟩ := C.exists_eq x
    have e : (U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ f ⁻¹ᵁ Proj.basicOpen (grading k ι) (coord k j)) =
        U i ⊓ U j := by
      rw [← Scheme.Hom.comp_preimage, res]
      unfold φ
      rw [Proj.fromOfGlobalSections_preimage_basicOpen
        _ _ _ one_pos (ι_mem_homogeneousSubmodule k (ι → k) (Pi.basisFun k ι j)),
        vals, Scheme.Opens.ι_image_basicOpen_topIso_inv, R.locus]
    have eq := congrArg (fun V ↦ (U i).ι ⁻¹ᵁ V) e
    rw [(U i).ι.preimage_image_eq] at eq
    exact (show y ∈ _ ↔ y ∈ _ from SetLike.ext_iff.mp eq y).trans
      (and_iff_right y.property)
  exact pre

set_option backward.isDefEq.respectTransparency false in
include R in
theorem Ratios.to_space (cover : iSup U = ⊤) (aff : ∀ i, IsAffineOpen (U i)) :
    ∃ f : X ⟶ space k ι, f.IsOver (Spec (.of k)) ∧ IsAffineHom f := by
  let _ := Fintype.ofFinite ι
  obtain ⟨f, over, pre⟩ := R.charts (k := k) cover
  refine ⟨f, over, ?_⟩
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro y
  have cov := iSup_basicOpen_ι_eq_top k (ι → k) (Pi.basisFun k ι) (Pi.basisFun k ι).span_eq
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cov.ge (show y ∈ ⊤ from trivial))
  exact ⟨_, hi, Proj.isAffineOpen_basicOpen _ _
    (ι_mem_homogeneousSubmodule k (ι → k) _) one_pos, (pre i).symm ▸ aff i⟩

/-- The affine charts cut out by powers of an ample bundle give a finite
map to projective space as soon as the structure morphism is proper. -/
theorem finite_map (h : RegularSurface k X) :
    ∃ (J : Type u) (_ : Fintype J) (f : X ⟶ space k J),
      f.IsOver (Spec (.of k)) ∧ IsFinite f := by
  obtain ⟨a, amp⟩ := h.ample
  obtain ⟨L, J, fin, s, cover, aff⟩ := Ample.common amp
  obtain ⟨R⟩ := ratios L s
  obtain ⟨f, over, affine⟩ := R.to_space (k := k) cover aff
  have : IsProper (space k J ↘ Spec (.of k)) := by rw [over_eq_projToSpec]; infer_instance
  have : IsProper (f ≫ space k J ↘ Spec (.of k)) := by
    rw [HomIsOver.comp_over]; exact h.proper
  exact ⟨J, fin, f, over, IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨IsProper.of_comp f (space k J ↘ Spec (.of k)), affine⟩⟩

end Surfaces.Red.Coordinates

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X)

include h in
theorem coherent_finite (M : X.Modules) [M.IsFinitePresentation] (i : ℕ) :
    FiniteDimensional k (Cohomology M i) := by
  obtain ⟨J, fin, f, over, hf⟩ := Coordinates.finite_map h
  have : IsProper (Coordinates.space k J ↘ Spec (.of k)) := by
    rw [over_eq_projToSpec]
    infer_instance
  have : IsNoetherian (Coordinates.space k J) :=
    isNoetherian_of_finiteType (Coordinates.space k J ↘ Spec (.of k))
  apply (f.moduleFinite_cohomology_pushforward_iff_of_isAffineHom k M i).mp
  exact finite_cohomology_of_isProjectiveOver k _ _

include h in
theorem cohomologyBounds : CohomologyBounds k X := by
  refine ⟨fun L i _ ↦ h.coherent_finite L.obj i, fun t L ↦ ?_⟩
  let _ := curveOver k t
  have := h.prime_curve t
  exact Modification.vanish k L

end Surfaces.Red.RegularSurface
