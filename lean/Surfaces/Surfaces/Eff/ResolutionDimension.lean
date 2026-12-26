/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ResolutionTwist
public import Surfaces.Red.Duality.SurfaceTrace
public import TauCeti.AlgebraicGeometry.Cohomology.Localization
public import TauCeti.AlgebraicGeometry.Cohomology.MayerVietoris
public import Mathlib.RingTheory.LocalProperties.Submodule

/-! # Relative cohomological dimension of a surface resolution -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

namespace ResolutionDimensionOne

variable {X Y : Scheme.{u}}

/-- Vanishing over a principal cover of the affine base can be checked after
localizing the cohomology module upstairs at the pulled-back functions. -/
theorem localize [IsAffine Y] [CompactSpace X] [QuasiSeparatedSpace X]
    (g : X ⟶ Y) (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (loc : ∀ y : Y, ∃ r : Γ(Y, ⊤), y ∈ Y.basicOpen r ∧
      Subsingleton (cohomologyOn M n (g ⁻¹ᵁ Y.basicOpen r))) :
    Subsingleton (Cohomology M n) := by
  let s : Set Γ(Y, ⊤) := {r | Subsingleton (cohomologyOn M n (g ⁻¹ᵁ Y.basicOpen r))}
  have span : Ideal.span s = ⊤ := by
    apply (isAffineOpen_top Y).iSup_basicOpen_eq_self_iff.mp
    refine top_unique fun y _ ↦ ?_
    obtain ⟨r, hy, hr⟩ := loc y
    exact (le_iSup (fun t : s ↦ Y.basicOpen t.val) ⟨r, hr⟩) hy
  let t := g.appTop.hom '' s
  have ht : Ideal.span t = ⊤ := by
    rw [show t = g.appTop.hom '' s from rfl, ← Ideal.map_span, span, Ideal.map_top]
  let F (r : t) := cohomologyOnResLinear M n (le_top : X.basicOpen r.val ≤ ⊤)
  have inst (r : t) : IsLocalizedModule.Away r.val (F r) :=
    isLocalizedModule_cohomologyOnResLinear_basicOpen M r.val n
  constructor
  intro x y
  apply (cohomologyOnTopLinearEquiv M n).symm.injective
  apply Module.eq_of_isLocalized_span t ht _ F
  rintro ⟨_, r, hr, rfl⟩
  change Subsingleton (cohomologyOn M n (g ⁻¹ᵁ Y.basicOpen r)) at hr
  rw [Scheme.preimage_basicOpen] at hr
  exact @Subsingleton.elim _ hr _ _

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [IsProper (Y ↘ Spec (.of k))]

/-- Each point has a neighborhood over whose affine subopens two affine charts
suffice. Properness lets the same two charts work near the entire exceptional image. -/
theorem charts_of_finite [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (dim : topologicalKrullDim X = 2) {J : Type u} [Finite J]
    (q : X ⟶ Coordinates.space k J) [IsFinite q]
    (f : X ⟶ Y) [IsModification f] (y : Y) :
    ∃ T : Y.Opens, y ∈ T ∧ ∀ D : Y.Opens, D ≤ T → IsAffineOpen D →
      ∃ V W : X.Opens, IsAffineOpen V ∧ IsAffineOpen W ∧ f ⁻¹ᵁ D = V ⊔ W := by
  by_cases hy : y ∈ f.isoLocus
  · refine ⟨f.isoLocus, hy, fun D le aff ↦ ?_⟩
    have := f.le_isoLocus_iff.mp le
    have : IsAffine D.toScheme := aff
    have a : IsAffineOpen (f ⁻¹ᵁ D) := IsAffine.of_isIso (f ∣_ D)
    exact ⟨_, _, a, a, (sup_idem _).symm⟩
  have : Nonempty (f ⁻¹ᵁ f.isoLocus) :=
    (IsModification.witness_isoLocus f).dense_preimage.nonempty.to_subtype
  obtain ⟨V, W, hv, hw, cov⟩ := RegularSurface.two_more_of_finite dim q (f ⁻¹ᵁ f.isoLocus)
  let T : Y.Opens := ⟨(f '' (↑(V ⊔ W) : Set X)ᶜ)ᶜ,
    (f.isClosedMap _ (V ⊔ W).isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨T, ?_, fun D le aff ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have m : x ∈ (f ⁻¹ᵁ f.isoLocus ⊔ V) ⊔ W := cov.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
    exact hx (m.imp_left fun a ↦ a.resolve_left hy)
  have inter (P : X.Opens) (hp : IsAffineOpen P) : IsAffineOpen (P ⊓ f ⁻¹ᵁ D) := by
    have : IsAffine P.toScheme := hp
    have : IsAffineHom (P.ι ≫ f) := IsAffineHom.of_comp _ (Y ↘ Spec (.of k))
    have a := aff.preimage (P.ι ≫ f)
    rw [Scheme.Hom.comp_preimage, ← P.ι.isAffineOpen_iff_of_isOpenImmersion,
      P.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at a
    exact a
  refine ⟨_, _, inter V hv, inter W hw, ?_⟩
  rw [← inf_sup_right, inf_eq_right.mpr]
  intro x hx
  by_contra out
  exact (le (show f x ∈ D from hx)) ⟨x, out, rfl⟩

theorem charts (h : RegularSurface k X) (f : X ⟶ Y) [IsModification f] (y : Y) :
    ∃ T : Y.Opens, y ∈ T ∧ ∀ D : Y.Opens, D ≤ T → IsAffineOpen D →
      ∃ V W : X.Opens, IsAffineOpen V ∧ IsAffineOpen W ∧ f ⁻¹ᵁ D = V ⊔ W := by
  have := h.integral
  have := h.proper
  obtain ⟨_, _, q, _, _⟩ := Coordinates.finite_map h
  exact charts_of_finite h.dimension q f y

theorem modification_vanishing [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (dim : topologicalKrullDim X = 2) {J : Type u} [Finite J]
    (q : X ⟶ Coordinates.space k J) [IsFinite q]
    (π : X ⟶ Y) [IsModification π] (U : Y.Opens) (hu : IsAffineOpen U)
    (M : (π ⁻¹ᵁ U).toScheme.Modules) [M.IsQuasicoherent] (n : ℕ) :
    Subsingleton (Cohomology M (n + 2)) := by
  let B := π ⁻¹ᵁ U
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : IsNoetherian B.toScheme := isNoetherian_of_finiteType B.ι
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have : B.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated B.ι
  have : IsAffine U.toScheme := hu
  apply ResolutionDimensionOne.localize (π.resLE U B le_rfl) M
  intro y
  obtain ⟨T, hy, charts⟩ := charts_of_finite dim q π (U.ι y)
  obtain ⟨r, le, mem⟩ := (isAffineOpen_top U.toScheme).exists_basicOpen_le
    (V := U.ι ⁻¹ᵁ T) ⟨y, hy⟩ trivial
  refine ⟨r, mem, ?_⟩
  let D := U.ι ''ᵁ U.toScheme.basicOpen r
  have dt : D ≤ T := (U.ι.image_mono le).trans (U.ι.image_preimage_le _)
  have aff : IsAffineOpen D :=
    U.ι.isAffineOpen_iff_of_isOpenImmersion.mpr ((isAffineOpen_top _).basicOpen r)
  obtain ⟨V, W, hv, hw, cov⟩ := charts D dt aff
  have sub : V ⊔ W ≤ B.ι.opensRange := by
    rw [← cov, Scheme.Opens.opensRange_ι]
    exact π.preimage_mono (U.ι_image_le _)
  have av := hv.preimage_of_isOpenImmersion B.ι (le_sup_left.trans sub)
  have aw := hw.preimage_of_isOpenImmersion B.ι (le_sup_right.trans sub)
  rw [Scheme.Hom.resLE_preimage, cov, Scheme.Hom.preimage_sup]
  exact subsingleton_cohomologyOn_sup_succ M (n + 1)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen M (av.inf aw) n)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen M av (n + 1))
    (subsingleton_cohomologyOn_succ_of_isAffineOpen M aw (n + 1))

end ResolutionDimensionOne

/-- The bound holds in every degree at least two and for quasi-coherent coefficients. -/
theorem resolution_vanishing {k : Type u} [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    (A : Desingularization (Y ↘ Spec (.of k))) (U : Y.Opens) (hu : IsAffineOpen U)
    (M : (A.σ ⁻¹ᵁ U).toScheme.Modules) [M.IsQuasicoherent] (n : ℕ) :
    Subsingleton (Cohomology M (n + 2)) := by
  have := A.regular.integral
  have := A.regular.proper
  obtain ⟨_, _, q, _, _⟩ := Coordinates.finite_map A.regular
  exact ResolutionDimensionOne.modification_vanishing A.regular.dimension q A.σ U hu M n

theorem resolutionDimensionOne (k : Type u) [Field k] : ResolutionDimensionOne k := by
  intro Y _ _ _ _ _ A U hu M fp
  exact resolution_vanishing A U hu M 0

/-- Relative Serre vanishing alone suffices for the excision argument. -/
theorem properExcision_of_relativeSerre {k : Type u} [Field k] (serre : RelativeSerreVanishing k) :
    ProperExcision k :=
  properExcision (resolutionApproximation serre (resolutionDimensionOne k))

end Surfaces.Eff
