/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NormalizeField

/-! # Normal height-one covers over their exact constants
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] {p : ℕ}

theorem height_stalk [IsNormalScheme X] [IsIntegral Y] (f : Y ⟶ X) [IsFinite f]
    [IsDominant f] (ht : Frobenius.HeightOne p f.functionFieldMap.hom) (x : Y) :
    Frobenius.HeightOne p (f.stalkMap x).hom := by
  obtain ⟨_, ⟨U, aff, rfl⟩, mem, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  apply Frobenius.stalk f x mem (aff.preimage f)
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := ((algebraMap X.functionField Y.functionField).comp
    (algebraMap Γ(X, U) X.functionField)).toAlgebra
  have : IsScalarTower Γ(X, U) X.functionField Y.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := functionField_isFractionRing_of_isAffineOpen X U aff
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen aff
  intro s
  obtain ⟨r, hr⟩ := Frobenius.descend_integral
    (IsScalarTower.toAlgHom Γ(X, U) X.functionField Y.functionField) _
    (Transfer.integral f aff s) (ht _)
  refine ⟨r, Y.germToFunctionField_injective _ ?_⟩
  rw [map_pow]
  exact (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) r).symm.trans hr

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Fact p.Prime] [CharP k p]

theorem normalize_cover (h : RegularSurface k X) (L : Type u) [Field L]
    [Algebra X.functionField L] [FiniteDimensional X.functionField L]
    (height : Frobenius.HeightOne p (algebraMap X.functionField L)) :
    ∃ (b : HeightCover k X p) (e : b.Y.functionField ≃+* L), ∀ a : X.functionField,
      e (b.f.functionFieldMap.hom a) = algebraMap X.functionField L a := by
  have := h.proper
  have := h.regularScheme
  let g := fieldPoint X L
  let f := g.fromNormalization
  have : IsFinite f := isFinite_fromNormalization_of_locallyOfFiniteType (X ↘ Spec (.of k)) L
  have : IsDominant f := fieldNormalization_dominant X L
  have : IsNormalScheme g.normalization := isNormalScheme_normalization_of_field (K := L) g
  obtain ⟨e, eq⟩ := normalization_equiv X L
  have ht : Frobenius.HeightOne p f.functionFieldMap.hom := by
    intro z
    obtain ⟨a, ha⟩ := height (e z)
    exact ⟨a, e.injective ((eq a).trans (ha.trans (map_pow e z p).symm))⟩
  obtain ⟨-, -, -, -, uni⟩ := root_factor f
    (Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (characteristic k p)) ht
  let _ : g.normalization.Over (Spec (.of k)) := ⟨f ≫ (X ↘ Spec (.of k))⟩
  have : IsProper (g.normalization ↘ Spec (.of k)) := inferInstanceAs (IsProper (f ≫ _))
  obtain ⟨F, field', alg', over, fin, proper, const, comm⟩ := exact_field k g.normalization
  have : IsFinite (Spec.algebraMap k F) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let b : HeightCover k X p :=
    ⟨F, field', Spec.algebraMap k F, inferInstance, g.normalization, over, inferInstance,
      inferInstance, proper, const, f, inferInstance, uni, height_stalk f ht, comm.symm⟩
  exact ⟨b, e, eq⟩

end Surfaces.Eff
