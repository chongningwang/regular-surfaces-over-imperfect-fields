/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SpreadIdeals
public import Surfaces.Eff.SectionIdeal
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk

/-! # Finite sets of ideals controlling line bundles and ampleness
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface LinearSystem TopologicalSpace

namespace FieldLimit

variable {X Y : Scheme.{u}} {k K : Type u} [Field k] [Field K]

theorem affine_open [Algebra k K]
    {x : X ⟶ Spec (.of K)} {y : Y ⟶ Spec (.of k)} {g : X ⟶ Y}
    (sq : IsPullback g x y (Spec.algebraMap k K)) (U : Y.Opens)
    (aff : IsAffineOpen (g ⁻¹ᵁ U)) : IsAffineOpen U := by
  have q := (isPullback_morphismRestrict g U).paste_vert sq
  have : IsAffine (g ⁻¹ᵁ U : X.Opens) := aff
  have : IsAffineHom (U.ι ≫ y) := MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) q.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ (isAffineHom_of_isAffine _)
  exact isAffine_of_isAffineHom (U.ι ≫ y)

theorem ideal_class {I J : X.IdealSheafData} (eff : I.IsEffectiveCartier)
    (eff' : J.IsEffectiveCartier) (eq : I = J) :
    mk eff.toInvertibleSheaf = mk eff'.toInvertibleSheaf := by
  subst J
  rfl

theorem lines [X.Over (Spec (.of K))] (h : RegularSurface K X)
    (L : LineBundleClass X) :
    ∃ t : Finset X.IdealSheafData,
    ∀ {Y : Scheme.{u}} [IsLocallyNoetherian Y] (g : X ⟶ Y) [Flat g] [Surjective g],
      (∀ I ∈ t, ∃ J : Y.IdealSheafData, J.comap g = I) →
        ∃ M : LineBundleClass Y, pullback g M = L := by
  classical
  obtain ⟨D, rfl⟩ := h.line_surjective L
  refine ⟨D.support.image prime, ?_⟩
  intro Y _ g _ _ desc
  simp_rw [← pullbackHom_apply]
  apply MonoidHom.mem_range.mp
  unfold RegularSurface.line
  refine (pullbackHom g).range.prod_mem fun i hi ↦ ?_
  apply (pullbackHom g).range.zpow_mem
  apply (pullbackHom g).range.inv_mem
  obtain ⟨J, e⟩ := desc (prime i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have eff : (J.comap g).IsEffectiveCartier := e.symm ▸ h.cartier i
  have eff' := Scheme.IdealSheafData.IsEffectiveCartier.of_comap g eff
  refine ⟨mk eff'.toInvertibleSheaf, ?_⟩
  rw [pullbackHom_apply, eff'.pullback_mk_toInvertibleSheaf eff]
  exact ideal_class _ _ e

theorem cover [IsIntegral X] {A : LineBundleClass X} (ample : A.IsAmple) :
    ∃ t : Finset X.IdealSheafData, ∀ x : X,
      ∃ (I : X.IdealSheafData) (_ : I ∈ t) (eff : I.IsEffectiveCartier),
        x ∈ outside I ∧ IsAffineOpen (outside I) ∧
        ∃ n : ℕ, 0 < n ∧ mk eff.toInvertibleSheaf = (A ^ n)⁻¹ := by
  classical
  have : CompactSpace X := ample.compactSpace
  have atPoint (x : X) :
      ∃ (I : X.IdealSheafData) (eff : I.IsEffectiveCartier),
        x ∈ outside I ∧ IsAffineOpen (outside I) ∧
        ∃ n : ℕ, 0 < n ∧ mk eff.toInvertibleSheaf = (A ^ n)⁻¹ := by
    obtain ⟨n, pos, L, eq, s, mem, aff⟩ := ample.exists_isAffineOpen_nonvanishingLocus x
    obtain ⟨I, eff, rep, e⟩ := ideal_of_section (L := L) (s := s) ⟨x, mem⟩
    exact ⟨I, eff, e.symm ▸ mem, e.symm ▸ aff, n, pos, by rw [rep, eq]⟩
  choose I eff mem aff power using atPoint
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (outside (I x) : Set X))
    (fun x ↦ (outside (I x)).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem x⟩)
  refine ⟨T.image I, fun x ↦ ?_⟩
  obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
  exact ⟨I y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, eff y, hx, aff y, power y⟩

theorem ample_model [X.Over (Spec (.of K))] (h : RegularSurface K X) :
    ∃ t : Finset X.IdealSheafData,
    ∀ (k : Type u) [Field k] [Algebra k K] {Y : Scheme.{u}} (g : X ⟶ Y)
      (y : Y ⟶ Spec (.of k)),
      IsPullback g (X ↘ Spec (.of K)) y (Spec.algebraMap k K) →
      (∀ I ∈ t, ∃ J : Y.IdealSheafData, J.comap g = I) →
        ∃ M : LineBundleClass Y, M.IsAmple := by
  classical
  have := h.integral
  have := h.proper
  obtain ⟨A, ha⟩ := h.ample
  obtain ⟨s, hs⟩ := lines h A
  obtain ⟨t, ht⟩ := cover ha
  refine ⟨s ∪ t, ?_⟩
  intro k _ _ Y g y sq desc
  have : Flat g := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback sq.flip inferInstance
  have := proper sq
  have := isNoetherian_of_finiteType y
  have := integral_descend g
  obtain ⟨M, rep⟩ := hs g (fun I hI ↦ desc I (Finset.mem_union_left _ hI))
  refine ⟨M, inferInstance, fun y₀ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := g.surjective y₀
  obtain ⟨I, hI, eff, mem, aff, n, hn, eq⟩ := ht x
  obtain ⟨J, rfl⟩ := desc I (Finset.mem_union_right _ hI)
  have down := Scheme.IdealSheafData.IsEffectiveCartier.of_comap g eff
  have p : mk down.toInvertibleSheaf = (M ^ n)⁻¹ := by
    apply field_injective sq
    rw [down.pullback_mk_toInvertibleSheaf eff, pullback_inv, pullback_pow, rep, eq]
  obtain ⟨L, e⟩ := mk_surjective (M ^ n)
  have one : mk (L.tensorProduct down.toInvertibleSheaf) = 1 := by
    rw [mk_tensorProduct, e, p, mul_inv_cancel]
  obtain ⟨u, gen, -⟩ := global_frame one
  obtain ⟨v, loc⟩ := cut_open J L down (V := ⊤) ⟨u, top_unique gen⟩
  rw [top_inf_eq] at loc
  have out : outside (J.comap g) = g ⁻¹ᵁ outside J := by
    unfold outside
    simp only [Scheme.IdealSheafData.support_comap]
    rfl
  rw [out] at aff mem
  exact ⟨n, hn, L, e, v, loc.symm ▸ (show g x ∈ outside J from mem),
    loc.symm ▸ affine_open sq _ aff⟩

end FieldLimit

end Surfaces.Eff
