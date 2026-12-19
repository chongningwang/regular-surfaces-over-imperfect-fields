/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Model

/-! # Primitivity detects an integral generating tuple

If the top diagonal product is primitive in the local tensor lattice,
the constants in the tuple generate the whole normalized ring over its
intersection with the lower function field. The argument contracts the
top product against the entire integral dual.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Surfaces.Red.Canonical
open scoped TensorProduct

variable {E L ι : Type*} [Field E] [Field L] [Algebra E L] [Fintype ι]
  {p : ℕ} [ExpChar L p] {B : Subring L} {x b : ι → L}

theorem primitive_generators [FiniteDimensional E L] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E L))
    (gen : Algebra.adjoin E (Set.range x) = ⊤) (reg : ∀ i, x i ∈ B) (nz : top E p x ≠ 0)
    (loc : Generates E B b) (rat : Algebra.adjoin E (Set.range b) = ⊤)
    {d : L} (eq : top E p x = d • top E p b) (unit : d⁻¹ ∈ B)
    (τ : (L →ₗ[E] E) ≃ₗ[E] L)
    (act : ∀ (z : L) φ, τ (φ.comp (LinearMap.mul E _ z)) = z * τ φ)
    (g : L) (crit : ∀ φ, IntegralDual B φ ↔ g * τ φ ∈ B) :
    Generates E B x := by
  classical
  obtain ⟨w, nw, ann, eval⟩ := represents (Module.finBasis E L) τ act
  obtain ⟨a, rfl⟩ := scalar hp ht gen nz ann
  have na : a ≠ 0 := fun h ↦ nw (by rw [h, zero_smul])
  have nd : d ≠ 0 := fun h ↦ nz (by rw [eq, h, zero_smul])
  have nb : top E p b ≠ 0 := fun h ↦ nz (by rw [eq, h, smul_zero])
  have ha : g * a ∈ B := by
    have h : g * a * d ∈ B := by
      rw [← lattice_iff hp ht loc nb, mul_smul, ← eq, mul_smul, lattice_dual hp ht loc rat nb]
      intro φ hφ
      rw [contract_smul, eval]
      exact (crit φ).mp hφ
    simpa only [mul_assoc, mul_inv_cancel₀ nd, mul_one] using B.mul_mem h unit
  let A := Subring.closure ((B : Set L) ∩ Set.range (algebraMap E L) ∪ Set.range x)
  have le : A ≤ B := Subring.closure_le.mpr (by
    rintro _ (⟨h, -⟩ | ⟨i, rfl⟩)
    · exact h
    exact reg i)
  have mem : top E p x ∈ lattice E A := by
    unfold top volume
    refine (lattice E A).prod_mem fun i _ ↦ (lattice E A).pow_mem ?_ _
    exact Algebra.subset_adjoin ⟨x i, Subring.subset_closure (Or.inr (Set.mem_range_self i)), rfl⟩
  refine le_antisymm le ?_
  intro z hz
  let φ := τ.symm (a * z)
  have φz : τ φ = a * z := τ.apply_symm_apply _
  have hφ := (crit φ).mpr (by rw [φz, ← mul_assoc]; exact B.mul_mem ha hz)
  have hA : IntegralDual A φ := fun y hy ↦
    Subring.subset_closure (Or.inl ⟨hφ y (le hy), Set.mem_range_self _⟩)
  have f := eval φ
  rw [contract_smul, φz] at f
  exact mul_left_cancel₀ na f ▸ contract_integral hA mem

variable {E : Type u} [Field E] {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
  [Algebra E Y.functionField] {n : ℕ} {C : SchemeWeilDivisor Y}

/-- The top product records the determinant of the change from a local
p-basis to a fixed rational tuple. The power p−1 is taken before comparison. -/
structure DeterminantDivisor (E : Type*) [Field E] [Algebra E Y.functionField]
    (p : ℕ) {n : ℕ} (x : Fin n → Y.functionField) (C : SchemeWeilDivisor Y) : Prop where
  dimension : Module.finrank E Y.functionField = p ^ n
  generate : Algebra.adjoin E (Set.range x) = ⊤
  regular : ∀ t : CodimensionOnePoint Y, ∀ i, x i ∈ localRing t
  compare : ∀ t : CodimensionOnePoint Y, ∀ b : Fin n → Y.functionField,
    Generates E (localRing t) b → Algebra.adjoin E (Set.range b) = ⊤ →
    ∃ d ∈ localRing t, d ≠ 0 ∧ top E p x = (d ^ (p - 1)) • top E p b ∧
      C t = Y.ord d (t : Y)

theorem DeterminantDivisor.generates [IsNormalScheme Y] [ExpChar Y.functionField p]
    {x : Fin n → Y.functionField} (c : DeterminantDivisor E p x C)
    (hp : 1 < p) (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (bases : LocalBases E Y (Fin n)) {D : SchemeWeilDivisor Y} (dual : FiniteDuality E D)
    (t : CodimensionOnePoint Y) (zero : C t = 0) : Generates E (localRing t) x := by
  have : FiniteDimensional E Y.functionField :=
    Module.finite_of_finrank_pos (c.dimension.symm ▸ pow_pos (by omega) _)
  obtain ⟨b, loc, gen⟩ := bases t
  obtain ⟨d, _, _, eq, val⟩ := c.compare t b loc gen
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have unit : d⁻¹ ∈ localRing t :=
    Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (by rw [Scheme.ord_inv, ← val, zero, neg_zero])
  obtain ⟨τ, act, f⟩ := dual
  obtain ⟨g, -, -, crit⟩ := f t
  exact primitive_generators (B := localRing t) (x := x) (b := b) (d := d ^ (p - 1))
    hp ht c.generate (c.regular t) (top_ne (E := E) (x := x) hp ht c.dimension c.generate)
    loc gen eq (by rw [← inv_pow]; exact (localRing t).pow_mem unit _) τ act g crit

end Surfaces.Eff
