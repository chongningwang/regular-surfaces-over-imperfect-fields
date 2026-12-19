/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Derivatives
public import Surfaces.Red.Birational

/-! # Non-reduced base change forces a nonconstant minor -/

public section
noncomputable section

namespace Surfaces.Red.Canonical

open scoped TensorProduct
open KaehlerDifferential

variable {k K E L ι : Type*} [Field k] [Field K] [Field E] [Field L] [Fintype ι]
  [Algebra k E] [Algebra k K] [Algebra k L] [Algebra E L] [Algebra K L]
  [IsScalarTower k E L] [IsScalarTower k K L] [IsIntegrallyClosedIn k E]
  [Algebra.IsIntegral k K] {p : ℕ}

private theorem disjoint [ExpChar L p] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E L))
    {x : ι → L} (gen : Algebra.adjoin E (Set.range x) = ⊤) (nz : top E p x ≠ 0)
    (b : Module.Basis ι L Ω[L⁄E])
    (stable : ∀ z : K, ∀ i, b.repr (D E L (algebraMap K L z)) i ∈ Set.range (algebraMap K L))
    {J : Type*} {v : J → E} (li : LinearIndependent k v) :
    LinearIndependent K (fun i ↦ algebraMap E L (v i)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro f eq j hj
    by_contra ne
    let g (i) := (f j)⁻¹ * f i
    have gj : g j = 1 := inv_mul_cancel₀ ne
    have sum : ∑ i ∈ s, (v i) • algebraMap K L (g i) = 0 := by
      have h := congrArg ((f j)⁻¹ • ·) eq
      rw [Finset.smul_sum, smul_zero] at h
      simpa only [g, Algebra.smul_def, map_mul, ← mul_assoc, mul_comm (algebraMap E L _)] using h
    have const (l : ι) (i : J) (hi : i ∈ s) : b.repr (D E L (algebraMap K L (g i))) l = 0 := by
      let δ := (b.coord l).compDer (D E L)
      have h := congrArg δ sum
      rw [map_sum, map_zero] at h
      choose r hr using fun i ↦ stable (g i) l
      have hsum : ∑ i ∈ s, r i • algebraMap E L (v i) = 0 := by
        rw [← h]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [δ.map_smul, Algebra.smul_def, Algebra.smul_def, hr, mul_comm]
        rfl
      have rj : r j = 0 := (algebraMap K L).injective (by rw [hr, gj]; simp)
      rw [← Finset.add_sum_erase _ _ hj, rj, zero_smul, zero_add] at hsum
      rw [← hr]
      by_cases he : i = j
      · simp [he, rj]
      rw [ih _ (Finset.erase_ssubset hj) r hsum i (Finset.mem_erase.mpr ⟨he, hi⟩), map_zero]
    have base (i : J) (hi : i ∈ s) : ∃ a : k, algebraMap k L a = algebraMap K L (g i) := by
      have zero : D E L (algebraMap K L (g i)) = 0 :=
        b.repr.injective (by ext l; rw [map_zero]; exact const l i hi)
      obtain ⟨e, he⟩ := constants hp ht gen nz zero
      have int : IsIntegral k e := (isIntegral_algebraMap_iff (B := L)).mp
        (he.symm ▸ isIntegral_algebraMap_iff.mpr (Algebra.IsIntegral.isIntegral (g i)))
      obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral int
      exact ⟨a, by rw [IsScalarTower.algebraMap_apply k E L, ha, he]⟩
    choose! a ha using base
    have dep : ∑ i ∈ s, a i • v i = 0 := by
      apply (algebraMap E L).injective
      rw [map_sum, map_zero, ← sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ha i hi,
        Algebra.smul_def, mul_comm]
    have h := ha j hj
    rw [linearIndependent_iff'.mp li s a dep j hj, map_zero, gj, map_one] at h
    exact zero_ne_one h

theorem variation [ExpChar L p] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E L))
    {x : ι → L} (gen : Algebra.adjoin E (Set.range x) = ⊤) (nz : top E p x ≠ 0)
    (bad : ¬ IsReduced (K ⊗[k] E)) (cx : ∀ i, x i ∈ Set.range (algebraMap K L)) :
    ∃ (y : ι → L) (a : L), (∀ i, y i ∈ Set.range (algebraMap K L)) ∧
      a ∉ Set.range (algebraMap K L) ∧ top E p y = (a ^ (p - 1)) • top E p x := by
  classical
  obtain ⟨b, hb⟩ := differential_basis hp ht gen nz
  by_cases h : ∀ z : K, ∀ i, b.repr (D E L (algebraMap K L z)) i ∈ Set.range (algebraMap K L)
  · exfalso
    let u := Module.Free.chooseBasis k E
    have li := disjoint hp ht gen nz b h u.linearIndependent
    let f : K ⊗[k] E →ₐ[K] L := Algebra.TensorProduct.lift (Algebra.ofId K L)
      (IsScalarTower.toAlgHom k E L) (fun _ _ ↦ Commute.all _ _)
    apply bad
    apply isReduced_of_injective f
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    let c := (u.baseChange K).repr z
    have exp := (u.baseChange K).linearCombination_repr z
    change Finsupp.linearCombination K _ c = z at exp
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at exp
    rw [← exp, map_sum] at hz
    have eq : ∑ i ∈ c.support, c i • algebraMap E L (u i) = 0 := by
      rw [← hz]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Module.Basis.baseChange_apply]
      simp [f]
    rw [← exp]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [linearIndependent_iff'.mp li c.support c eq i hi, zero_smul]
  push Not at h
  obtain ⟨z, i, hi⟩ := h
  refine ⟨Function.update x i (algebraMap K L z), _, ?_, hi, replace ht gen ?_ i⟩
  · intro j
    by_cases e : j = i
    · simp [e]
    simpa [e] using cx j
  · simpa only [hb] using (b.sum_repr (D E L (algebraMap K L z))).symm

end Surfaces.Red.Canonical
