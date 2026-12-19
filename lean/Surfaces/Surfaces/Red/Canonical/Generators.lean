/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Derivatives
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-! # Choosing a p-basis from a generating set of a finite height-one field extension -/

public section
noncomputable section

namespace Surfaces.Red.Canonical

open scoped TensorProduct IntermediateField
open IntermediateField Module

universe u

variable {E L : Type u} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
  {p n : ℕ} [ExpChar E p]

omit [FiniteDimensional E L] in
theorem inseparable (ht : Frobenius.HeightOne p (algebraMap E L)) :
    IsPurelyInseparable E L := by
  apply (isPurelyInseparable_iff_pow_mem E p).mpr
  exact fun z ↦ ⟨1, by rw [pow_one]; exact ht z⟩

/-- A nontrivial extension in the tower consumes at least a factor p of the degree. -/
theorem generators (hp : 1 < p) (ht : Frobenius.HeightOne p (algebraMap E L))
    (dim : finrank E L ≤ p ^ n) {S : Set L} (s : S.Nonempty) (gen : adjoin E S = ⊤) :
    ∃ x : Fin n → L, Set.range x ⊆ S ∧ adjoin E (Set.range x) = ⊤ := by
  classical
  induction n generalizing E with
  | zero =>
    have eq : (⊤ : IntermediateField E L) = ⊥ :=
      finrank_eq_one_iff.mp (by rw [finrank_top']; exact le_antisymm dim finrank_pos)
    refine ⟨Fin.elim0, by simp, ?_⟩
    exact top_unique (eq.le.trans bot_le)
  | succ n ih =>
    by_cases sub : S ⊆ (⊥ : IntermediateField E L)
    · obtain ⟨a, ha⟩ := s
      refine ⟨fun _ ↦ a, by simpa, top_unique ?_⟩
      exact gen.ge.trans ((adjoin_le_iff.mpr sub).trans bot_le)
    obtain ⟨a, ha, ne⟩ := Set.not_subset.mp sub
    let F := E⟮a⟯
    have ht' : Frobenius.HeightOne p (algebraMap E F) := by
      intro z
      obtain ⟨c, hc⟩ := ht z.val
      exact ⟨c, Subtype.ext hc⟩
    have := inseparable ht'
    have lower : p ≤ finrank E F := by
      obtain ⟨m, hm⟩ := IsPurelyInseparable.finrank_eq_pow E F p
      have h : m ≠ 0 := fun e ↦ ne
        (finrank_adjoin_simple_eq_one_iff.mp (hm.trans (by rw [e, pow_zero])))
      rw [hm]
      exact Nat.le_self_pow h _
    have next : finrank F L ≤ p ^ n := by
      rw [← finrank_mul_finrank E F L, pow_succ'] at dim
      exact le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ lower).trans dim) (by omega)
    have hF : Frobenius.HeightOne p (algebraMap F L) := by
      intro z
      obtain ⟨c, hc⟩ := ht z
      exact ⟨algebraMap E F c, (IsScalarTower.algebraMap_apply E F L c).symm.trans hc⟩
    obtain ⟨x, hx, e⟩ := ih hF next (adjoin_eq_top_of_adjoin_eq_top E gen)
    refine ⟨Fin.cons a x, ?_, ?_⟩
    · rw [Fin.range_cons]
      exact Set.insert_subset ha hx
    rw [Fin.range_cons, ← Set.singleton_union, ← adjoin_adjoin_left, e, restrictScalars_top]

omit [FiniteDimensional E L] [ExpChar E p] in
theorem top_ne [ExpChar L p] (hp : 1 < p) (ht : Frobenius.HeightOne p (algebraMap E L))
    (dim : finrank E L = p ^ n) {x : Fin n → L} (gen : Algebra.adjoin E (Set.range x) = ⊤) :
    top E p x ≠ 0 := by
  classical
  have sp : ⊤ ≤ Submodule.span L (Set.range (mon (p := p) (diff E ∘ x))) :=
    fun z _ ↦ span_monomials _ hp (fun i ↦ diff_nil E ht _) (tensor_gen E x gen z)
  have li := linearIndependent_of_top_le_span_of_card_eq_finrank sp
    (by rw [finrank_baseChange, dim, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  exact li.ne_zero (fun _ ↦ ⟨p - 1, by omega⟩)

end Surfaces.Red.Canonical
