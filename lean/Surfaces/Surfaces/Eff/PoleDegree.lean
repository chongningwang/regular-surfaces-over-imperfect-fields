/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveRelations
public import Surfaces.Eff.JacobianTransform
public import Surfaces.Eff.FiberWeight

/-! # The degree of a point carrying a pole relation

Divide by a coefficient of largest pole order and reduce modulo the
maximal ideal. At a rational point this would already give a linear
relation over the p-th powers of the ground field.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open IsLocalRing Canonical

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [IsNormalScheme X] {b : X} {p : ℕ}

theorem PoleRelation.normalize (r : PoleRelation k p b) :
    ∃ (s : X.presheaf.stalk b) (w : r.ι → X.presheaf.stalk b) (j : r.ι),
      ¬ IsUnit s ∧ w j = 1 ∧ ∀ i, algebraMap _ X.functionField (w i) =
        r.z i * algebraMap _ X.functionField s := by
  classical
  have := Scheme.IsCurveOver.isNoetherian k X
  let t : CodimensionOnePoint X := ⟨b, closed_codim k r.closed⟩
  obtain ⟨i, hi⟩ := r.pole
  have neg : X.ord (r.z i) b < 0 := lt_of_not_ge (mt (mem_localRing_iff t _).mpr hi)
  obtain ⟨j, -, small⟩ := Finset.univ.exists_min_image (fun i ↦ X.ord (r.z i) b)
    ⟨i, Finset.mem_univ i⟩
  have low : X.ord (r.z j) b < 0 := (small _ (Finset.mem_univ i)).trans_lt neg
  have nz : r.z j ≠ 0 := fun h ↦ low.not_ge
    ((mem_localRing_iff t _).mp (h.symm ▸ (localRing t).zero_mem))
  have inv : (r.z j)⁻¹ ∈ ringAt b := by
    apply (mem_localRing_iff t _).mpr
    rw [Scheme.ord_inv]
    exact neg_nonneg.mpr low.le
  obtain ⟨s, hs⟩ := inv
  have ratios (l) : r.z l * algebraMap _ X.functionField s ∈ ringAt b := by
    rw [hs, ← div_eq_mul_inv]
    by_cases z : r.z l = 0
    · rw [z, zero_div]
      exact (ringAt b).zero_mem
    apply (mem_localRing_iff t _).mpr
    rw [Scheme.ord_div _ z nz]
    exact sub_nonneg.mpr (small _ (Finset.mem_univ l))
  choose w e using ratios
  refine ⟨s, w, j, ?_, ?_, e⟩
  · rintro ⟨u, rfl⟩
    apply low.not_ge
    apply (mem_localRing_iff t _).mp
    refine ⟨↑u⁻¹, ?_⟩
    apply mul_left_cancel₀ (show algebraMap _ X.functionField (u : X.presheaf.stalk b) ≠ 0 by
      rw [hs]; exact inv_ne_zero nz)
    rw [← map_mul, Units.mul_inv, map_one, show algebraMap _ X.functionField
      (u : X.presheaf.stalk b) = _ from hs, inv_mul_cancel₀ nz]
  · apply IsFractionRing.injective (X.presheaf.stalk b) X.functionField
    rw [e, hs, mul_inv_cancel₀ nz, map_one]

theorem PoleRelation.degree (r : PoleRelation k p b) (hp : 0 < p) :
    2 ≤ (X ↘ Spec (.of k)).residueDegree b := by
  have pos := (X ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed r.closed
  by_contra! lt
  have one : (X ↘ Spec (.of k)).residueDegree b = 1 := by omega
  rw [Scheme.Hom.residueDegree_eq_finrank, ← Scheme.residueFieldBaseAlgebra_eq_compHom k,
    Algebra.finrank_eq_one_iff_bijective_algebraMap] at one
  obtain ⟨s, w, j, notunit, unit, e⟩ := r.normalize
  obtain ⟨u, hu⟩ := r.regular
  let A := X.presheaf.stalk b
  let f := algebraMap A X.functionField
  have eq : ∑ i, w i ^ p * algebraMap k A (r.a i) = u * s ^ p := by
    apply IsFractionRing.injective A X.functionField
    change f _ = f _
    change f u = ∑ i, r.a i • r.z i ^ p at hu
    simp only [map_sum, map_mul, map_pow, hu, Finset.sum_mul, Algebra.smul_def]
    apply Finset.sum_congr rfl
    intro i _
    rw [show f (w i) = r.z i * f s from e i,
      show f (algebraMap k A (r.a i)) = _ from
        (IsScalarTower.algebraMap_apply k A X.functionField (r.a i)).symm, mul_pow]
    ring
  let ρ := algebraMap A (X.residueField b)
  choose c hc using fun i ↦ one.2 (ρ (w i))
  have red : ρ s = 0 := (residue_eq_zero_iff s).mpr notunit
  have z : ∑ i, c i ^ p * r.a i = 0 := by
    apply (algebraMap k (X.residueField b)).injective
    have l := congrArg ρ eq
    simp only [map_sum, map_mul, map_pow, red, zero_pow hp.ne', mul_zero] at l
    simp only [map_sum, map_mul, map_pow, hc, map_zero]
    exact l
  have x := hc j
  rw [r.independent c z j, unit, map_zero, map_one] at x
  exact zero_ne_one x

end Surfaces.Eff
