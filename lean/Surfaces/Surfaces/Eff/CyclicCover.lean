/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TwistOrders

/-! # A normal finite cover adjoining one p-th root

We keep the structure map to the original ground field. The calculation
of its global functions comes after the local normality calculation.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {S : Scheme.{u}} [IsIntegral S] {p : ℕ} {b : S.functionField}

/-- The normalized purely inseparable cover with the indicated generic basis. -/
structure CyclicCover (p : ℕ) (b : S.functionField) where
  Y : Scheme.{u}
  integral : IsIntegral Y
  normal : IsNormalScheme Y
  f : Y ⟶ S
  finite : IsFinite f
  universal : IsUniversalHomeomorphism f
  basis : let _ := integral; let _ := universal; let _ := f.functionFieldMap.hom.toAlgebra
          PowerBasis S.functionField Y.functionField
  dim : let _ := integral; let _ := universal; let _ := f.functionFieldMap.hom.toAlgebra
        basis.dim = p
  eq : let _ := integral; let _ := universal; let _ := f.functionFieldMap.hom.toAlgebra
       basis.gen ^ p = f.functionFieldMap.hom b

namespace CyclicCover

variable (c : CyclicCover p b)

instance : IsIntegral c.Y := c.integral
instance : IsNormalScheme c.Y := c.normal
instance : IsFinite c.f := c.finite
instance : IsUniversalHomeomorphism c.f := c.universal

noncomputable abbrev root : c.Y.functionField :=
  let _ := c.f.functionFieldMap.hom.toAlgebra
  c.basis.gen

theorem root_pow : c.root ^ p = c.f.functionFieldMap.hom b := c.eq

theorem generate :
    let _ := c.f.functionFieldMap.hom.toAlgebra
    Algebra.adjoin S.functionField {c.root} = ⊤ := by
  intro _
  exact c.basis.adjoin_gen_eq_top

variable (k : Type u) [Field k] [S.Over (Spec (.of k))]

noncomputable abbrev over : c.Y.Over (Spec (.of k)) := ⟨c.f ≫ (S ↘ Spec (.of k))⟩

theorem proper [IsProper (S ↘ Spec (.of k))] :
    let _ := c.over k
    IsProper (c.Y ↘ Spec (.of k)) := by
  intro _
  exact inferInstanceAs (IsProper (c.f ≫ (S ↘ Spec (.of k))))

variable [Fact p.Prime] [CharP k p] [IsNormalScheme S]

include k in
theorem height (x : c.Y) : Frobenius.HeightOne p (c.f.stalkMap x).hom := by
  let _ := c.f.functionFieldMap.hom.toAlgebra
  have := charP_of_injective_ringHom (algebraMap k S.functionField).injective p
  have := charP_of_injective_ringHom c.f.functionFieldMap.hom.injective p
  exact height_stalk c.f (height_single c.generate ⟨b, c.root_pow.symm⟩) x

open Polynomial

theorem exists_of_nonpower [LocallyOfFiniteType (S ↘ Spec (.of k))]
    (nonpower : ∀ a : S.functionField, a ^ p ≠ b) : Nonempty (CyclicCover p b) := by
  let P := X ^ p - C b
  have irr : Irreducible P := irreducible_X_pow_sub_C_of_prime Fact.out nonpower
  let _ : Fact (Irreducible P) := ⟨irr⟩
  let B := AdjoinRoot.powerBasis irr.ne_zero
  have dim : B.dim = p := (AdjoinRoot.powerBasis_dim _).trans (natDegree_X_pow_sub_C _)
  have pow : algebraMap S.functionField (AdjoinRoot P) b = B.gen ^ p :=
    (root_X_pow_sub_C_pow p b).symm
  have := charP_of_injective_ringHom (algebraMap k S.functionField).injective p
  have := charP_of_injective_ringHom (algebraMap S.functionField (AdjoinRoot P)).injective p
  have := Module.finite_of_finrank_pos (R := S.functionField) (M := AdjoinRoot P)
    (by rw [B.finrank, dim]; exact (Fact.out : p.Prime).pos)
  let g := fieldPoint S (AdjoinRoot P)
  let f := g.fromNormalization
  have : IsFinite f := isFinite_fromNormalization_of_locallyOfFiniteType
    (S ↘ Spec (.of k)) (AdjoinRoot P)
  have : IsDominant f := fieldNormalization_dominant S (AdjoinRoot P)
  have : IsNormalScheme g.normalization :=
    isNormalScheme_normalization_of_field (K := AdjoinRoot P) g
  obtain ⟨e, comm⟩ := normalization_equiv S (AdjoinRoot P)
  have ht : Frobenius.HeightOne p f.functionFieldMap.hom := by
    intro z
    obtain ⟨a, ha⟩ := height_single B.adjoin_gen_eq_top ⟨b, pow⟩ (e z)
    exact ⟨a, e.injective ((comm a).trans (ha.trans (map_pow e z p).symm))⟩
  obtain ⟨-, -, -, -, uni⟩ := root_factor f
    (Scheme.natCast_eq_zero_of_hom (S ↘ Spec (.of k)) (characteristic k p)) ht
  let _ := f.functionFieldMap.hom.toAlgebra
  let j : g.normalization.functionField ≃ₐ[S.functionField] AdjoinRoot P :=
    AlgEquiv.ofRingEquiv (f := e) comm
  refine ⟨g.normalization, inferInstance, inferInstance, f, inferInstance, uni,
    B.map j.symm, dim, ?_⟩
  change (j.symm B.gen) ^ p = algebraMap S.functionField g.normalization.functionField b
  rw [← map_pow, ← pow, j.symm.commutes]

end CyclicCover

end Surfaces.Eff
