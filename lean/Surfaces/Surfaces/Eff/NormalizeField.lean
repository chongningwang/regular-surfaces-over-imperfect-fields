/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlphaClass
public import TauCeti.AlgebraicGeometry.Normalization.Finite

/-! # Function field of the normalization in a finite extension

On a nonempty affine open, both candidate fields are fraction fields of
the same integral closure. The resulting isomorphism commutes with pullback.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {X : Scheme.{u}} [IsIntegral X] {L : Type u} [Field L]
  [Algebra X.functionField L] [FiniteDimensional X.functionField L]

noncomputable abbrev fieldPoint (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L]
    [Algebra X.functionField L] : Spec (.of L) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫ X.fromSpecStalk (genericPoint X)

instance fieldPoint_dominant (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L]
    [Algebra X.functionField L] : IsDominant (fieldPoint X L) := by
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap X.functionField L))) :=
    ⟨fun _ ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  unfold fieldPoint
  infer_instance

instance fieldNormalization_dominant (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L]
    [Algebra X.functionField L] : IsDominant (fieldPoint X L).fromNormalization := by
  let g := fieldPoint X L
  apply isDominant_iff_genericPoint_eq.mpr
  rw [← g.toNormalization.genericPoint_eq_of_isDominant, ← Scheme.Hom.comp_apply,
    g.toNormalization_fromNormalization]
  exact (fieldPoint X L).genericPoint_eq_of_isDominant

set_option backward.isDefEq.respectTransparency false in
theorem normalization_equiv (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L]
    [Algebra X.functionField L] [FiniteDimensional X.functionField L] :
    let g := fieldPoint X L
    ∃ e : g.normalization.functionField ≃+* L, ∀ a : X.functionField,
      e (g.fromNormalization.functionFieldMap.hom a) = algebraMap X.functionField L a := by
  intro g
  obtain ⟨_, ⟨U, aff, rfl⟩, mem, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  let _ := (g.app U).hom.toAlgebra
  let _ : Algebra Γ(X, U) L :=
    ((algebraMap X.functionField L).comp (algebraMap Γ(X, U) X.functionField)).toAlgebra
  have : IsScalarTower Γ(X, U) X.functionField L := .of_algebraMap_eq' rfl
  have := functionField_isFractionRing_of_isAffineOpen X U aff
  have := integralClosure.isFractionRing_of_finite_extension (A := Γ(X, U)) X.functionField L
  let f := g.fromNormalization
  have : IsDominant f := fieldNormalization_dominant X L
  have := functionField_isFractionRing_of_isAffineOpen g.normalization (f ⁻¹ᵁ U) (aff.preimage f)
  let t := (Scheme.algEquivAppPreimageSpecExtension (X := X) (U := U) L).mapIntegralClosure
  let e := (g.normalizationObjIso aff).commRingCatIsoToRingEquiv.trans t.symm.toRingEquiv
  let a : g.normalization.functionField ≃+* L := IsFractionRing.ringEquivOfRingEquiv e
  refine ⟨a, fun x ↦ DFunLike.congr_fun (show a.toRingHom.comp f.functionFieldMap.hom =
    algebraMap X.functionField L from ?_) x⟩
  apply IsFractionRing.ringHom_ext (A := Γ(X, U))
  intro s
  have he : e (f.app U s) = algebraMap Γ(X, U) (integralClosure Γ(X, U) L) s := by
    have hs := ConcreteCategory.congr_hom (g.fromNormalization_app aff) s
    have key : (g.normalizationObjIso aff).hom (f.app U s) =
        algebraMap Γ(X, U) (integralClosure Γ(X, U) Γ(Spec (.of L), g ⁻¹ᵁ U)) s := by
      change (g.normalizationObjIso aff).hom (g.fromNormalization.app U s) = _
      rw [hs, ConcreteCategory.comp_apply]
      exact Iso.inv_hom_id_apply _ _
    exact (congrArg t.symm key).trans (t.symm.commutes _)
  change a (f.functionFieldMap.hom (X.germToFunctionField U s)) = _
  have comp := ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) s
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at comp
  refine (congrArg a comp).trans ?_
  change IsFractionRing.ringEquivOfRingEquiv e
    (algebraMap Γ(g.normalization, f ⁻¹ᵁ U) g.normalization.functionField (f.app U s)) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, he]
  rfl

end Surfaces.Eff
