/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Pencils.Pencil

/-! # The ideal class group of the generic curve -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [IsDomain A] [IsRegularRing A] {t : A}

open Polynomial

/-- For a pencil with finitely many exceptional fibers the remaining group is
the ideal class group of the generic curve, taken modulo squares. -/
theorem GoodPencil.classGroup_iff (ht : GoodPencil k t) (dim : ringKrullDim A ≤ 2) :
    let _ := IsLocalization.isDomain_localization (denominators_le ht.1)
    Finite (CommRing.Pic A ⧸ (powMonoidHom (α := CommRing.Pic A) 2).range) ↔
      Finite (ClassGroup (GenericRing k t) ⧸
        (powMonoidHom (α := ClassGroup (GenericRing k t)) 2).range) := by
  intro dom
  have d : topologicalKrullDim (Spec (.of A)) ≤ 2 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans_le dim
  let e := (ClassGroup.equivPic (GenericRing k t)).toAdditive
  rw [ht.finite_iff d, finite_squares_iff, finite_squares_iff]
  exact ⟨fun h ↦ h.map (f := e.symm.toAddMonoidHom) e.symm.surjective,
    fun h ↦ h.map (f := e.toAddMonoidHom) e.surjective⟩

/-- This includes a generic fiber isomorphic to an open in the affine line
whose coordinate ring is a localization of a polynomial ring over a field. -/
theorem GoodPencil.finite_of_pid (ht : GoodPencil k t) (dim : ringKrullDim A ≤ 2)
    [IsPrincipalIdealRing (GenericRing k t)] :
    Finite (CommRing.Pic A ⧸ (powMonoidHom (α := CommRing.Pic A) 2).range) := by
  have := IsLocalization.isDomain_localization (denominators_le ht.1)
  exact (ht.classGroup_iff dim).mpr inferInstance

/-- Finiteness for affine curves over the rational function field. The field
map is explicit so that no choice of scalar tower enters the hypothesis. -/
@[expose] def CurveClasses (k : Type u) [Field k] : Prop :=
  ∀ (B : Type u) [CommRing B] [IsDedekindDomain B] (f : FractionRing k[X] →+* B),
    f.FiniteType → Finite (ClassGroup B ⧸ (powMonoidHom (α := ClassGroup B) 2).range)

/-- The geometric choice still required to apply generic restriction. -/
@[expose] def SurfacePencils (k : Type u) [Field k] : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsDomain A]
    [IsRegularRing A], ringKrullDim A = 2 → ∃ t : A, GoodPencil k t

theorem GoodPencil.finite_of_curve [Algebra.FiniteType k A] (ht : GoodPencil k t)
    (dim : ringKrullDim A ≤ 2) (fin : CurveClasses k) :
    Finite (CommRing.Pic A ⧸ (powMonoidHom (α := CommRing.Pic A) 2).range) := by
  have := generic_dedekind ht.1 dim
  obtain ⟨f, ft, _⟩ := generic_finite_type k t
  exact (ht.classGroup_iff dim).mpr (fin _ f ft)

omit [IsAlgClosed k] in
/-- Transport an affine ring calculation to a smooth affine surface. -/
theorem affine_of_regular_rings
    (calcPic : ∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [IsDomain R]
      [IsRegularRing R], ringKrullDim R = 2 →
        Finite (CommRing.Pic R ⧸ (powMonoidHom (α := CommRing.Pic R) 2).range))
    (S : Scheme.{u}) [IsAffine S] [IsIntegral S] (f : S ⟶ Spec (.of k)) [Smooth f]
    (dim : topologicalKrullDim S = 2) :
    Finite (CommRing.Pic Γ(S, ⊤) ⧸ (powMonoidHom (α := CommRing.Pic Γ(S, ⊤)) 2).range) := by
  let : Algebra k Γ(S, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
  have : Algebra.FiniteType k Γ(S, ⊤) := f.finiteType_ΓSpecIso_inv_comp_appLE (isAffineOpen_top S)
  have := IsRegular.of_smooth f
  have : IsRegularRing Γ(S, ⊤) := IsRegular.component_regular (X := S) ⟨_, isAffineOpen_top S⟩
  have d : ringKrullDim Γ(S, ⊤) = 2 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (S.isoSpec.inv.topologicalKrullDim_eq_of_isClosedMap_of_surjective
      S.isoSpec.inv.isClosedMap).trans dim
  exact calcPic Γ(S, ⊤) d

/-- Apply the affine calculation to the actual coordinate ring of a smooth surface. -/
theorem affine_of_pencils (pick : SurfacePencils k) (fin : CurveClasses k)
    (S : Scheme.{u}) [IsAffine S] [IsIntegral S] (f : S ⟶ Spec (.of k)) [Smooth f]
    (dim : topologicalKrullDim S = 2) :
    Finite (CommRing.Pic Γ(S, ⊤) ⧸ (powMonoidHom (α := CommRing.Pic Γ(S, ⊤)) 2).range) := by
  apply affine_of_regular_rings _ S f dim
  intro R _ _ _ _ _ d
  obtain ⟨t, ht⟩ := pick R d
  exact ht.finite_of_curve d.le fin

end Surfaces.Red.Kummer
