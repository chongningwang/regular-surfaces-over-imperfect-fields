/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Formula

/-! # Finite duality and the diagonal annihilator -/

public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Surfaces.Red.Canonical

variable {E L ι : Type*} [Field E] [Field L] [Algebra E L] [Fintype ι] {p : ℕ}

/-- The integral dual, inside the rational dual. The downstairs ring is
the inverse image of B in E. -/
@[expose] def IntegralDual (B : Subring L) (φ : L →ₗ[E] E) : Prop :=
  ∀ z ∈ B, algebraMap E L (φ z) ∈ B

def contract (φ : L →ₗ[E] E) : L ⊗[E] L →ₗ[E] L :=
  (TensorProduct.rid E L).toLinearMap.comp (TensorProduct.map LinearMap.id φ)

theorem contract_tmul (φ : L →ₗ[E] E) (x y : L) :
    contract φ (x ⊗ₜ[E] y) = φ y • x := TensorProduct.rid_tmul _ _

theorem contract_smul (φ : L →ₗ[E] E) (a : L) (v : L ⊗[E] L) :
    contract φ (a • v) = a * contract φ v := by
  induction v using TensorProduct.inductionOn with
  | add _ _ x y => rw [smul_add, map_add, x, y, map_add, mul_add]
  | tmul x y =>
    rw [TensorProduct.smul_tmul', contract_tmul, contract_tmul, smul_eq_mul, mul_smul_comm]

theorem reconstruct (b : Module.Basis ι E L) (v : L ⊗[E] L) :
    ∑ i, contract (b.coord i) v ⊗ₜ[E] b i = v := by
  induction v using TensorProduct.inductionOn with
  | add _ _ x y => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, x, y]
  | tmul x y =>
    simp only [contract_tmul, TensorProduct.smul_tmul, Module.Basis.coord_apply,
      ← TensorProduct.tmul_sum, b.sum_repr]

theorem contract_smul_eq (φ : L →ₗ[E] E) (a : L) (v : L ⊗[E] L) :
    a * contract φ v = contract φ ((a ⊗ₜ[E] 1) * v) := by
  rw [← contract_smul, Algebra.smul_def a v]
  rfl

theorem contract_integral {B : Subring L} {φ : L →ₗ[E] E} (dual : IntegralDual B φ)
    {w : L ⊗[E] L} (hw : w ∈ lattice E B) : contract φ w ∈ B := by
  let P (v : L ⊗[E] L) := ∀ z ∈ B, contract φ ((1 ⊗ₜ[E] z) * v) ∈ B
  have aux : ∀ v, P v → P (w * v) := by
    induction hw using Algebra.adjoin_induction with
    | algebraMap a =>
      intro v hv z hz
      rw [mul_left_comm]
      change contract φ ((a.val ⊗ₜ[E] 1) * _) ∈ B
      rw [← contract_smul_eq]
      exact B.mul_mem a.property (hv z hz)
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      intro v hv z hz
      rw [diff, sub_mul, mul_sub, map_sub]
      apply B.sub_mem
      · rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        exact hv _ (B.mul_mem hz ha)
      rw [mul_left_comm, ← contract_smul_eq]
      exact B.mul_mem ha (hv z hz)
    | add a b _ _ x y =>
      intro v hv z hz
      rw [add_mul, mul_add, map_add]
      exact B.add_mem (x v hv z hz) (y v hv z hz)
    | mul a b _ _ x y =>
      intro v hv
      rw [mul_assoc]
      exact x _ (y _ hv)
  have one : P 1 := by
    intro z hz
    rw [mul_one, contract_tmul, Algebra.smul_def, mul_one]
    exact dual z hz
  simpa [← Algebra.TensorProduct.one_def] using aux 1 one 1 B.one_mem

theorem integral_coordinates [ExpChar L p] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E L))
    {x : ι → L} {B : Subring L} (gen : Generates E B x)
    (b : Module.Basis (ι → Fin p) E L) (hb : ∀ i, b i = mon x i) (i : ι → Fin p) :
    IntegralDual B (b.coord i) := by
  classical
  let A := B.comap (algebraMap E L)
  let _ : Algebra A L := ((algebraMap E L).comp A.subtype).toAlgebra
  have reg (j) : x j ∈ B := gen ▸ Subring.subset_closure (Or.inr (Set.mem_range_self j))
  have pow (j) : ∃ a, algebraMap A L a = x j ^ p := by
    obtain ⟨a, ha⟩ := ht (x j)
    exact ⟨⟨a, show algebraMap E L a ∈ B from ha.symm ▸ B.pow_mem (reg j) p⟩, ha⟩
  intro z hz
  have mem : z ∈ Algebra.adjoin A (Set.range x) := by
    change z ∈ (Algebra.adjoin A (Set.range x)).toSubring
    rw [Algebra.adjoin_eq_ring_closure]
    rw [← gen] at hz
    apply Subring.closure_mono _ hz
    rintro _ (⟨h, a, rfl⟩ | h)
    · exact Or.inl ⟨⟨a, h⟩, rfl⟩
    exact Or.inr h
  have sp := span_powers x hp pow mem
  clear hz mem
  induction sp using Submodule.span_induction with
  | zero => simp
  | mem a ha =>
    obtain ⟨j, rfl⟩ := ha
    rw [← hb, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
    split <;> simp
  | add a b _ _ ha hb => rw [map_add, map_add]; exact B.add_mem ha hb
  | smul a z _ h =>
    rw [Algebra.smul_def]
    change algebraMap E L (b.coord i (algebraMap E L a.val * z)) ∈ B
    rw [← Algebra.smul_def]
    rw [map_smul, smul_eq_mul, map_mul]
    exact B.mul_mem a.property h

theorem lattice_dual [ExpChar L p] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E L))
    {x : ι → L} {B : Subring L} (loc : Generates E B x)
    (gen : Algebra.adjoin E (Set.range x) = ⊤) (nz : top E p x ≠ 0)
    (w : L ⊗[E] L) :
    w ∈ lattice E B ↔ ∀ φ : L →ₗ[E] E, IntegralDual B φ → contract φ w ∈ B := by
  classical
  refine ⟨fun hw _ h ↦ contract_integral h hw, fun tests ↦ ?_⟩
  obtain ⟨b, hb⟩ := rational_basis hp ht gen nz
  rw [← reconstruct b w]
  let U := lattice E B
  apply U.sum_mem
  intro i _
  have reg : b i ∈ B := by
    rw [hb, mon]
    exact B.prod_mem fun j _ ↦ B.pow_mem
      (loc ▸ Subring.subset_closure (Or.inr (Set.mem_range_self j))) _
  have left (a : L) (ha : a ∈ B) : a ⊗ₜ[E] (1 : L) ∈ U := U.algebraMap_mem ⟨a, ha⟩
  have right : (1 : L) ⊗ₜ[E] b i ∈ U := by
    have d : diff E (b i) ∈ U := Algebra.subset_adjoin ⟨_, reg, rfl⟩
    simpa [diff] using U.add_mem d (left _ reg)
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using
    U.mul_mem (left _ (tests _ (integral_coordinates hp ht loc b hb i))) right

omit [Fintype ι] in
theorem represents [Finite ι] (b : Module.Basis ι E L) (τ : (L →ₗ[E] E) ≃ₗ[E] L)
    (action : ∀ (z : L) φ, τ (φ.comp (LinearMap.mul E _ z)) = z * τ φ) :
    ∃ w : L ⊗[E] L, w ≠ 0 ∧ diagonal E w ∧ ∀ φ, contract φ w = τ φ := by
  classical
  let _ := Fintype.ofFinite ι
  let w := ∑ i, τ (b.coord i) ⊗ₜ[E] b i
  have eval (φ) : contract φ w = τ φ := by
    have e : (∑ i, φ (b i) • b.coord i) = φ := by
      apply b.ext
      intro i
      simp
    unfold w
    rw [map_sum]
    simp only [contract_tmul, ← map_smul, ← map_sum, e]
  refine ⟨w, ?_, ?_, eval⟩
  · intro h
    have := eval (τ.symm 1)
    rw [h, map_zero, LinearEquiv.apply_symm_apply] at this
    exact zero_ne_one this
  intro z
  have eq (v : L ⊗[E] L) (φ : L →ₗ[E] E) :
      contract φ ((1 ⊗ₜ[E] z) * v) = contract (φ.comp (LinearMap.mul E _ z)) v := by
    induction v using TensorProduct.inductionOn with
    | tmul a c =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, contract_tmul, contract_tmul]
      rfl
    | add a c ha hc => rw [mul_add, map_add, ha, hc, map_add]
  rw [← reconstruct b (diff E z * w)]
  apply Finset.sum_eq_zero
  intro i _
  rw [diff, sub_mul, map_sub, eq, ← contract_smul_eq, eval, eval, action, sub_self,
    TensorProduct.zero_tmul]

private theorem test_dual {B : Subring L}
    {τ : (L →ₗ[E] E) → L} {w : L ⊗[E] L} (ev : ∀ φ, contract φ w = τ φ)
    {g : L} (unit : ∃ φ, g * τ φ = 1) (crit : ∀ φ, IntegralDual B φ ↔ g * τ φ ∈ B)
    (a : L) :
    (∀ φ, IntegralDual B φ → contract φ (a • g • w) ∈ B) ↔ a ∈ B := by
  have value (φ) : contract φ (a • g • w) = a * (g * τ φ) := by
    rw [contract_smul, contract_smul, ev]
  constructor
  · intro h
    obtain ⟨φ, one⟩ := unit
    have m := h φ ((crit φ).mpr (by rw [one]; exact B.one_mem))
    rwa [value, one, mul_one] at m
  intro ha φ hφ
  rw [value]
  exact B.mul_mem ha ((crit φ).mp hφ)

universe u

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [Algebra E Y.functionField]

/-- In a rational trivialization of the relative dualizing sheaf, the local
dual module Hom_A(B,A) is the fractional ideal g⁻¹B of the divisor D.
This condition does not mention p, differentials or the correction divisor. -/
@[expose] def FiniteDuality (E : Type*) [Field E] [Algebra E Y.functionField]
    (D : SchemeWeilDivisor Y) : Prop :=
  ∃ τ : (Y.functionField →ₗ[E] E) ≃ₗ[E] Y.functionField,
    (∀ (z : Y.functionField) φ, τ (φ.comp (LinearMap.mul E _ z)) = z * τ φ) ∧
    ∀ t : CodimensionOnePoint Y, ∃ g : Y.functionField, g ≠ 0 ∧ Y.ord g (t : Y) = D t ∧
      ∀ φ, IntegralDual (localRing t) φ ↔ g * τ φ ∈ localRing t

private theorem local_test [ExpChar L p] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E L))
    {B : Subring L} {b : ι → L} (loc : Generates E B b)
    (gen : Algebra.adjoin E (Set.range b) = ⊤) (nz : top E p b ≠ 0)
    {τ : (L →ₗ[E] E) → L} {w : L ⊗[E] L} (ev : ∀ φ, contract φ w = τ φ)
    {g : L} (unit : ∃ φ, g * τ φ = 1) (crit : ∀ φ, IntegralDual B φ ↔ g * τ φ ∈ B)
    (a : L) : a • g • w ∈ lattice E B ↔ a ∈ B :=
  Iff.trans (lattice_dual hp ht loc gen nz (a • g • w)) (test_dual ev unit crit a)

theorem relative_of_duality [ExpChar Y.functionField p] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    [FiniteDimensional E Y.functionField]
    (bases : LocalBases E Y ι)
    (nonzero : ∀ b : ι → Y.functionField, Algebra.adjoin E (Set.range b) = ⊤ → top E p b ≠ 0)
    {D : SchemeWeilDivisor Y} (dual : FiniteDuality E D) : Relative E D := by
  classical
  obtain ⟨τ, action, test⟩ := dual
  obtain ⟨w, nz, ann, ev⟩ := represents (Module.finBasis E Y.functionField) τ action
  refine ⟨w, nz, ann, fun t ↦ ?_⟩
  obtain ⟨g, ng, ord, crit⟩ := test t
  obtain ⟨b, loc, gen⟩ := bases t
  have unit : ∃ φ, g * τ φ = 1 := by
    exact ⟨τ.symm g⁻¹, by rw [LinearEquiv.apply_symm_apply, mul_inv_cancel₀ ng]⟩
  refine ⟨g, ng, ord, fun a ↦ ?_⟩
  exact local_test hp ht loc gen (nonzero b gen) ev unit crit a

end Surfaces.Red.Canonical
