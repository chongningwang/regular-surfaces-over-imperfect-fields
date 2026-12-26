/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FlasqueQuotient

/-! # Rational representatives for first cohomology of a divisor

A family of local representatives belongs to the image of a single rational
function precisely when the corresponding global principal part is trivial.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Limits Scheme.Modules SchemeWeilDivisor

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- A lower bound on the order at every prime in an open. -/
@[expose] def HasOrder (U : X.Opens) (D : SchemeWeilDivisor X) (a : X.functionField) : Prop :=
  a ≠ 0 → ∀ i : CodimensionOnePoint X, (i : X) ∈ U → D i ≤ Scheme.ord a (i : X)

/-- Principal parts with pole bounds given by the negative of the divisor. -/
@[expose] def PartsVanish (D : SchemeWeilDivisor X) : Prop :=
  ∀ (U : X → X.Opens), (∀ x, x ∈ U x) → ∀ w : X → X.functionField,
    (∀ x y, HasOrder (U x ⊓ U y) D (w x - w y)) →
    ∃ a : X.functionField, ∀ x, HasOrder (U x) D (a - w x)

section
variable [∀ i : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (i : X))]

@[expose] noncomputable def principalPart (D : SchemeWeilDivisor X) (U : X.Opens) [Nonempty U]
    (a : X.functionField) : Γ(cokernel D.sheafι, U) :=
  (cokernel.π D.sheafι).app U ((Scheme.rationalFunctionsEquiv U).symm a)

theorem principalPart_res (D : SchemeWeilDivisor X) {U V : X.Opens} [Nonempty U]
    [Nonempty V] (i : U ⟶ V) (a : X.functionField) :
    (cokernel D.sheafι).presheaf.map i.op (principalPart D V a) = principalPart D U a := by
  rw [principalPart, res_app, principalPart]
  congr 1
  apply (Scheme.rationalFunctionsEquiv U).injective
  rw [Scheme.rationalFunctionsEquiv_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem principalPart_eq (D : SchemeWeilDivisor X) (U : X.Opens) [Nonempty U]
    (a b : X.functionField) :
    principalPart D U a = principalPart D U b ↔ HasOrder U (-D) (a - b) := by
  rw [principalPart, principalPart, ← sub_eq_zero, ← map_sub, ← map_sub,
    cokernel_exact D.sheafι, range_sheafι_app, SetLike.mem_coe, mem_sections_iff,
    LinearEquiv.apply_symm_apply, HasOrder]
  simp only [Finsupp.neg_apply, ne_eq, ← or_iff_not_imp_left]
  rfl

theorem parts_iff (D : SchemeWeilDivisor X) :
    Subsingleton (Cohomology D.sheaf 1) ↔ PartsVanish (-D) := by
  rw [flasque_quotient D.sheafι]
  let F : TopCat.Sheaf AddCommGrpCat X :=
    ⟨(cokernel D.sheafι).presheaf, (cokernel D.sheafι).isSheaf⟩
  have arrange (U : X → X.Opens) (mem : ∀ x, x ∈ U x) (x : X) :
      Nonempty (U x) := ⟨x, mem x⟩
  have cover (U : X → X.Opens) (mem : ∀ x, x ∈ U x) : ⊤ ≤ iSup U :=
    fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem x⟩
  constructor
  · intro sur U mem w compat
    have := arrange U mem
    let s (x : X) := principalPart D (U x) (w x)
    have agree : TopCat.Presheaf.IsCompatible F.obj U s := by
      intro x y
      have : Nonempty (U x ⊓ U y : X.Opens) :=
        ⟨genericPoint X, Scheme.genericPoint_mem _, Scheme.genericPoint_mem _⟩
      exact (principalPart_res D (homOfLE inf_le_left) (w x)).trans
        (((principalPart_eq D _ _ _).mpr (compat x y)).trans
          (principalPart_res D (homOfLE inf_le_right) (w y)).symm)
    obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' U ⊤ (fun x ↦ (U x).leTop) (cover U mem) s agree
    obtain ⟨v, rfl⟩ := sur t
    refine ⟨Scheme.rationalFunctionsEquiv ⊤ v, fun x ↦ (principalPart_eq D _ _ _).mp ?_⟩
    rw [← principalPart_res D (U x).leTop, principalPart, LinearEquiv.symm_apply_apply]
    exact ht x
  · intro van t
    choose U mem lift using local_lifts (cokernel.π D.sheafι) t
    have := arrange U mem
    choose v hv using lift
    let w (x : X) := Scheme.rationalFunctionsEquiv (U x) (v x)
    have res (x : X) {W : X.Opens} [Nonempty W] (i : W ⟶ U x) :
        principalPart D W (w x) = (cokernel D.sheafι).presheaf.map W.leTop.op t := by
      rw [← principalPart_res D i, principalPart, show w x = _ from rfl,
        LinearEquiv.symm_apply_apply, hv, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    have compat (x y) : HasOrder (U x ⊓ U y) (-D) (w x - w y) := by
      have : Nonempty (U x ⊓ U y : X.Opens) :=
        ⟨genericPoint X, Scheme.genericPoint_mem _, Scheme.genericPoint_mem _⟩
      exact (principalPart_eq D _ _ _).mp
        ((res x (homOfLE inf_le_left)).trans (res y (homOfLE inf_le_right)).symm)
    obtain ⟨a, ha⟩ := van U mem w compat
    refine ⟨(Scheme.rationalFunctionsEquiv ⊤).symm a, ?_⟩
    refine F.eq_of_locally_eq' U ⊤ (fun x ↦ (U x).leTop) (cover U mem) _ t (fun x ↦ ?_)
    refine (principalPart_res D (U x).leTop a).trans
      (((principalPart_eq D _ _ _).mpr (ha x)).trans ?_)
    simp only [principalPart, w, LinearEquiv.symm_apply_apply]
    exact hv x

end

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

theorem middle_parts {k : Type u} [Field k] [X.Over (Spec (.of k))]
    (h : RegularSurface k X) (D : SchemeWeilDivisor X) :
    h.middle (-D) = 0 ↔ PartsVanish D := by
  have := h.proper
  have := h.regularScheme
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let _ : ∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨Q, eq, rep⟩ := cartier_line h (-D)
  obtain ⟨L, e⟩ := mk_surjective (h.line (-D))
  obtain ⟨iso⟩ := toLineBundleClass_eq_mk_iff.mp (rep.trans e.symm)
  let a := cohomologyBaseLinearEquivOfIso k (iso.symm ≪≫ Canonical.Normal.sheafIsoToWeilDivisor Q) 1
  have := h.cohomologyBounds.finite L 1 (by decide)
  have := Module.Finite.equiv a
  rw [h.middle_eq L e, Nat.cast_eq_zero, a.finrank_eq, Module.finrank_zero_iff, parts_iff,
    eq, neg_neg]

end Surfaces.Eff
