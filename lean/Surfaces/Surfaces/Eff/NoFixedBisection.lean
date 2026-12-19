/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.QuadraticDefect
public import Surfaces.Eff.BisectionUpper

/-! # Exclusion of a fixed bisection

The comparison takes place on the normalization of the prime. Since
normalization can only increase the Euler characteristic, the lower
bound on the poles there contradicts the derivative bound upstairs.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules

variable {k : Type u} [Field k] {S T B : Scheme.{u}}

theorem horizontal_finrank [IsIntegral S] [IsIntegral B] (f : S ⟶ B) [IsDominant f] :
    let _ := f.functionFieldMap.hom.toAlgebra
    Module.finrank B.functionField S.functionField = horizontalDegree f := by
  intro alg
  rw [horizontal_eq]
  exact Algebra.finrank_eq_of_equiv_equiv f.functionFieldMap.hom.rangeRestrictFieldEquiv
    (RingEquiv.refl _) rfl

theorem horizontal_modification [IsIntegral S] [IsIntegral T] [IsIntegral B]
    (ν : T ⟶ S) [IsModification ν] (f : S ⟶ B) [IsDominant f] :
    horizontalDegree (ν ≫ f) = horizontalDegree f := by
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := (ν ≫ f).functionFieldMap.hom.toAlgebra
  let e : S.functionField →ₗ[B.functionField] T.functionField :=
    { toFun := ν.functionFieldMap.hom
      map_add' := map_add _
      map_smul' a b := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.id_apply]
        change ν.functionFieldMap.hom (f.functionFieldMap.hom a) * _ =
          (ν ≫ f).functionFieldMap.hom a * _
        rw [Scheme.Hom.functionFieldMap_comp]
        rfl }
  rw [← horizontal_finrank f, ← horizontal_finrank (ν ≫ f)]
  exact (LinearEquiv.ofBijective e (Modification.bijective ν)).finrank_eq.symm

variable [CharP k 2]

theorem prime_defect [S.Over (Spec (.of k))] [S.IsCurveOver k]
    [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsNormalScheme B] [IsNoetherian B]
    (f : S ⟶ B) (base : f ≫ B ↘ Spec (.of k) = S ↘ Spec (.of k)) (two : horizontalDegree f = 2)
    (const : Function.Bijective (baseRingToGlobalSections k B))
    (gen : 0 < Scheme.genus k B) (large : 2 ≤ curveEuler k S) (j : CodimensionOnePoint B) :
    ∃ a : k, (∀ c : k, a ≠ c ^ 2) ∧ ∀ N : SchemeWeilDivisor B, 0 ≤ N →
      (∀ (t : CodimensionOnePoint B) (u v : B.functionField),
        0 ≤ B.ord (u ^ 2 + v ^ 2 * algebraMap k B.functionField a) (t : B) →
        0 ≤ B.ord v (t : B) + N t) → curveEuler k S ≤ baseDegree k N := by
  have := horizontal_dominant (σ := f) (two.symm ▸ (by decide : 0 < (2 : ℕ)))
  let R := (S.fromSpecStalk (genericPoint S)).normalization
  let ν : R ⟶ S := (S.fromSpecStalk (genericPoint S)).fromNormalization
  let _ : R.Over (Spec (.of k)) := ⟨ν ≫ S ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (S ↘ Spec (.of k))
  have := Scheme.IsCurveOver.isNoetherian k S
  have : R.IsCurveOver k := Scheme.IsCurveOver.of_isModification k ν
  have := Scheme.IsCurveOver.isNoetherian k R
  have le : curveEuler k S ≤ curveEuler k R := by
    have h := Scheme.genus_add_finrank_cohomology_zero_of_isModification k ν
    unfold curveEuler
    omega
  have over : (ν ≫ f) ≫ B ↘ Spec (.of k) = R ↘ Spec (.of k) := by
    rw [Category.assoc, base]
    rfl
  obtain ⟨a, ne, bound⟩ := quadratic_defect over ((horizontal_modification ν f).trans two)
    const gen (large.trans le) j
  exact ⟨a, ne, fun N eff good ↦ by have := bound N eff good; omega⟩

theorem FixedBisection.impossible {A : Model k} {r : NegativeRuling k A.X A.K}
    {D : SchemeWeilDivisor A.X} {i : CodimensionOnePoint A.X} (f : FixedBisection A r D i)
    {Y : Scheme.{u}} {μ : A.X ⟶ Y} [IsModification μ] [IsNoetherian Y]
    (amp : ∃ M : LineBundleClass Y, M.IsAmple)
    (minimal : ∀ j : CodimensionOnePoint A.X, IsClosed {μ (j : A.X)} → 0 ≤ row A.regular j A.K)
    {b : r.B} (gen : 0 < Scheme.genus k r.B) (rel : PoleRelation k 2 b) (w : PoleData k r.g μ D b)
    (detect : ∀ a : k, (∀ t, a ≠ t ^ 2) → ∃ d : Derivation ℤ A.X.functionField A.X.functionField,
      d (algebraMap k A.X.functionField a) ≠ 0 ∧ BoundedAt μ D d ∧
      InSystem D (d (algebraMap k A.X.functionField a))) : False := by
  have low := f.lower amp minimal gen rel w
  let _ := curveOver k i
  have := A.regular.prime_curve i
  have χ : curveEuler k (prime i).subscheme = weight k i - (curveGenus k i : ℤ) := by
    rw [curveEuler, Scheme.genus_def]
    rfl
  have base : onPrime r.g i ≫ r.B ↘ Spec (.of k) = (prime i).subscheme ↘ Spec (.of k) := by
    exact (Category.assoc _ _ _).trans (congrArg ((prime i).subschemeι ≫ ·) r.base)
  obtain ⟨a, ne, bound⟩ := prime_defect _ base f.two (r.base_constants A.regular) gen
    (low.trans_eq χ.symm) ⟨b, closed_codim k rel.closed⟩
  obtain ⟨d, nz, der, sec⟩ := detect a ne
  obtain ⟨P, line, ord⟩ := principal_order A.regular (Units.mk0 _ nz)
  have eff : 0 ≤ D + P := by
    intro t
    rw [Finsupp.add_apply, ord, add_comm]
    exact sec nz t
  obtain ⟨N, hn, small, good⟩ := f.quadratic_bound amp minimal line eff der nz ord
  have := bound N hn good
  omega

end Surfaces.Eff
