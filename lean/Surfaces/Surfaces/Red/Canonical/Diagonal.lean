/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Volume
public import Surfaces.Red.Frobenius.HeightOne
public import Mathlib.RingTheory.Kaehler.Basic

/-! # Integral changes of generators in a height-one extension -/

public section
noncomputable section

namespace Surfaces.Red.Canonical

open scoped TensorProduct
open KaehlerDifferential Matrix

variable (E : Type*) [Field E] {L ι : Type*} [Field L] [Algebra E L] [Fintype ι] {p : ℕ}

@[expose] def diff (a : L) : L ⊗[E] L := 1 ⊗ₜ[E] a - a ⊗ₜ[E] 1

@[expose] def top (p : ℕ) (x : ι → L) := volume p (diff E ∘ x)

private theorem tensor_nontrivial (E L : Type*) [Field E] [Field L] [Algebra E L] :
    Nontrivial (L ⊗[E] L) :=
  (Algebra.TensorProduct.lmul' E (S := L)).toRingHom.domain_nontrivial

theorem diff_nil [ExpChar L p] (ht : Frobenius.HeightOne p (algebraMap E L)) (a : L) :
    diff E a ^ p = 0 := by
  have := tensor_nontrivial E L
  have : ExpChar (L ⊗[E] L) p :=
    expChar_of_injective_algebraMap (algebraMap L (L ⊗[E] L)).injective p
  obtain ⟨b, hb⟩ := ht a
  rw [diff, sub_pow_expChar, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    one_pow, ← hb, sub_eq_zero]
  simpa [Algebra.smul_def] using
    (TensorProduct.smul_tmul b (1 : L) (1 : L)).symm

omit [Fintype ι] in
theorem diff_span (x : ι → L) (gen : Algebra.adjoin E (Set.range x) = ⊤) :
    Ideal.span (Set.range (diff E ∘ x)) = ideal E L := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact one_smul_sub_smul_one_mem_ideal E _
  let I := Ideal.span (Set.range (diff E ∘ x))
  rw [← span_range_eq_ideal]
  apply Ideal.span_le.mpr
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ Algebra.adjoin E (Set.range x) := by rw [gen]; trivial
  change diff E z ∈ I
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact Ideal.subset_span (Set.mem_range_self i)
  | algebraMap r =>
    have eq := TensorProduct.smul_tmul (R := E) r (1 : L) (1 : L)
    simp [Algebra.smul_def] at eq
    simp [diff, eq]
  | add a b _ _ ha hb =>
    simpa only [diff, TensorProduct.tmul_add, TensorProduct.add_tmul, add_sub_add_comm] using
      I.add_mem ha hb
  | mul a b _ _ ha hb =>
    have eq : diff E (a * b) = (1 ⊗ₜ[E] a) * diff E b + (b ⊗ₜ[E] 1) * diff E a := by
      simp only [diff, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        mul_comm b a]
      abel
    rw [eq]
    exact I.add_mem (I.mul_mem_left _ hb) (I.mul_mem_left _ ha)

variable {E}

/-- A system of generators of the local ring over the downstairs ring inside L. -/
@[expose] def Generates (E : Type*) [Field E] [Algebra E L] (B : Subring L) (x : ι → L) : Prop :=
  Subring.closure ((B : Set L) ∩ Set.range (algebraMap E L) ∪ Set.range x) = B

theorem coefficients {B : Subring L} {x : ι → L} (gen : Generates E B x)
    {z : L} (hz : z ∈ B) :
    ∃ v : ι → B, D E L z = ∑ i, (v i : L) • D E L (x i) := by
  rw [← gen] at hz
  induction hz using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨_, r, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, by simp⟩
    · classical
      exact ⟨Pi.single i 1, by simp [Pi.single_apply, apply_ite (fun z : B ↦ (z : L)), ite_smul]⟩
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, by simp [hu, hv, add_smul, Finset.sum_add_distrib]⟩
  | neg a _ ha =>
    obtain ⟨u, hu⟩ := ha
    exact ⟨-u, by simp [hu]⟩
  | mul a b ha hb ea eb =>
    obtain ⟨u, hu⟩ := ea
    obtain ⟨v, hv⟩ := eb
    rw [gen] at ha hb
    refine ⟨fun i ↦ ⟨a, ha⟩ * v i + ⟨b, hb⟩ * u i, ?_⟩
    simp [hu, hv, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

theorem linear_part (x : ι → L) (z : L) (v : ι → L)
    (lin : D E L z = ∑ j, v j • D E L (x j)) :
    diff E z - ∑ j, algebraMap L (L ⊗[E] L) (v j) * diff E (x j) ∈ ideal E L ^ 2 := by
  let d (a : L) : ideal E L := ⟨diff E a, one_smul_sub_smul_one_mem_ideal E a⟩
  let q := (fromIdeal E L).restrictScalars L
  have eq : q (d z - ∑ j, v j • d (x j)) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_smul]
    exact lin
  have mem := ((ideal E L).toCotangent_eq_zero _).mp eq
  simpa only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Algebra.smul_def, d] using mem

/-- For any tuple of regular elements the comparison scalar is a (p−1)-st
power with a regular root. No separability or smoothness is needed. -/
theorem comparison [ExpChar L p] (ht : Frobenius.HeightOne p (algebraMap E L))
    {B : Subring L} {x : ι → L} (gen : Generates E B x)
    (rat : Algebra.adjoin E (Set.range x) = ⊤)
    (y : ι → L) (reg : ∀ i, y i ∈ B) :
    ∃ a ∈ B, top E p y = (a ^ (p - 1)) • top E p x := by
  classical
  have := tensor_nontrivial E L
  have : ExpChar (L ⊗[E] L) p :=
    expChar_of_injective_algebraMap (algebraMap L (L ⊗[E] L)).injective p
  choose v hv using fun i ↦ coefficients gen (reg i)
  let A : Matrix ι ι B := Matrix.of v
  let M := A.map B.subtype
  refine ⟨M.det, ?_, ?_⟩
  · rw [show M.det = B.subtype A.det from (B.subtype.map_det A).symm]
    exact A.det.property
  rw [top, top, Algebra.smul_def]
  exact volume_change _ _ _ (diff_span E x rat) (fun i ↦ diff_nil E ht (x i))
    (fun i ↦ one_smul_sub_smul_one_mem_ideal E (y i)) M
    (fun i ↦ linear_part x _ (M i) (hv i))

end Surfaces.Red.Canonical
