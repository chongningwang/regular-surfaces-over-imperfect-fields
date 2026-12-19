/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.WitnessFormula

/-! # The Jacobian of a height-one cover

The determinant of a tuple of differentials, measured in the basis
of the rational generating tuple, is alternating and satisfies the
Leibniz identity in each entry. Its (p−1)st power is the change of
volume in the algebra of the diagonal.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Canonical KaehlerDifferential
open scoped TensorProduct

variable {L : Type u} [Field L] {n p : ℕ}

structure MultiDerivation (L : Type*) [Field L] (n : ℕ) where
  value : (Fin n → L) → L
  alt : ∀ y i j, i ≠ j → y i = y j → value y = 0
  add : ∀ y i a b, value (Function.update y i (a + b)) =
    value (Function.update y i a) + value (Function.update y i b)
  mul : ∀ y i a b, value (Function.update y i (a * b)) =
    a * value (Function.update y i b) + b * value (Function.update y i a)

instance : CoeFun (MultiDerivation L n) fun _ ↦ (Fin n → L) → L :=
  ⟨MultiDerivation.value⟩

variable {E : Type u} [Field E] [Algebra E L] {x : Fin n → L}

noncomputable def jacobian (b : Module.Basis (Fin n) L Ω[L⁄E]) : MultiDerivation L n where
  value y := b.det (D E L ∘ y)
  alt y i j ne eq := b.det.map_eq_zero_of_eq _ (congrArg (D E L) eq) ne
  add y i a c := by
    rw [Function.comp_update, map_add, b.det.map_update_add, Function.comp_update,
      Function.comp_update]
  mul y i a c := by
    rw [Function.comp_update, Derivation.leibniz, b.det.map_update_add, b.det.map_update_smul,
      b.det.map_update_smul, smul_eq_mul, smul_eq_mul, Function.comp_update, Function.comp_update]

theorem jacobian_top [ExpChar L p] (ht : Frobenius.HeightOne p (algebraMap E L))
    (gen : Algebra.adjoin E (Set.range x) = ⊤)
    (b : Module.Basis (Fin n) L Ω[L⁄E]) (hb : ∀ i, b i = D E L (x i))
    (y : Fin n → L) : top E p y = (jacobian b y ^ (p - 1)) • top E p x := by
  have : Nontrivial (L ⊗[E] L) :=
    (Algebra.TensorProduct.lmul' E (S := L)).toRingHom.domain_nontrivial
  have : ExpChar (L ⊗[E] L) p :=
    expChar_of_injective_algebraMap (algebraMap L (L ⊗[E] L)).injective p
  change top E p y = (b.det (D E L ∘ y) ^ (p - 1)) • top E p x
  rw [Module.Basis.det_apply, ← Matrix.det_transpose, top, top, Algebra.smul_def]
  refine volume_change _ _ _ (diff_span E x gen) (fun i ↦ diff_nil E ht (x i))
    (fun i ↦ one_smul_sub_smul_one_mem_ideal E (y i)) _ (fun i ↦ linear_part x _ _ ?_)
  simpa only [Matrix.transpose_apply, Module.Basis.toMatrix_apply, Function.comp_apply, hb] using
    (b.sum_repr (D E L (y i))).symm

theorem jacobian_root [ExpChar L p] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E L))
    (dim : Module.finrank E L = p ^ n) (gen : Algebra.adjoin E (Set.range x) = ⊤) :
    ∃ J : MultiDerivation L n, ∀ y, top E p y = (J y ^ (p - 1)) • top E p x := by
  have ne := Canonical.top_ne (E := E) (x := x) hp ht dim gen
  obtain ⟨b, hb⟩ := differential_basis hp ht gen ne
  exact ⟨jacobian b, jacobian_top ht gen b hb⟩


variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]

/-- The largest possible pole of the alternating derivation on tuples
of local functions, with attainment. -/
@[expose] def JacobianOrder (J : MultiDerivation Y.functionField n)
    (t : CodimensionOnePoint Y) (m : ℤ) : Prop :=
  (∀ y, (∀ i, y i ∈ localRing t) → J y ≠ 0 → -m ≤ Y.ord (J y) (t : Y)) ∧
    ∃ y, (∀ i, y i ∈ localRing t) ∧ J y ≠ 0 ∧ Y.ord (J y) (t : Y) = -m

theorem DeterminantDivisor.jacobian [Algebra E Y.functionField] [ExpChar Y.functionField p]
    {C : SchemeWeilDivisor Y} {x : Fin n → Y.functionField}
    (c : DeterminantDivisor E p x C) (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (bases : LocalBases E Y (Fin n)) :
    ∃ J : MultiDerivation Y.functionField n, ∀ t, JacobianOrder J t (C t) := by
  obtain ⟨J, eq⟩ := jacobian_root hp ht c.dimension c.generate
  refine ⟨J, fun t ↦ ?_⟩
  obtain ⟨b, loc, gen⟩ := bases t
  have nz := Canonical.top_ne (E := E) (x := b) hp ht c.dimension gen
  obtain ⟨d, _, nd, compare, val⟩ := c.compare t b loc gen
  have scale (y) {a : Y.functionField} (h : top E p y = a ^ (p - 1) • top E p b) :
      J y * d ≠ 0 ↔ a ≠ 0 := by
    rw [eq, compare, smul_smul, ← mul_pow] at h
    have q := smul_left_injective _ nz h
    rw [← pow_ne_zero_iff (by omega : p - 1 ≠ 0), q, pow_ne_zero_iff (by omega : p - 1 ≠ 0)]
  have ord (y) {a : Y.functionField} (ne : J y ≠ 0)
      (h : top E p y = a ^ (p - 1) • top E p b) :
      Y.ord (J y) (t : Y) + C t = Y.ord a (t : Y) := by
    rw [eq, compare, smul_smul, ← mul_pow] at h
    have q := smul_left_injective _ nz h
    apply mul_left_cancel₀ (show ((p - 1 : ℕ) : ℤ) ≠ 0 by omega)
    rw [val, ← Scheme.ord_mul ne nd, ← Scheme.ord_pow, q, Scheme.ord_pow]
  refine ⟨fun y reg ne ↦ ?_, b, fun i ↦ loc ▸ Subring.subset_closure (Or.inr
    (Set.mem_range_self i)), ?_⟩
  · obtain ⟨a, ha, comp⟩ := comparison ht loc gen y reg
    have := ord y ne comp
    have := regular_order t ha
    omega
  have triv : top E p b = (1 : Y.functionField) ^ (p - 1) • top E p b := by simp
  have ne := left_ne_zero_of_mul ((scale b triv).mpr one_ne_zero)
  have zero := ord b ne triv
  rw [Scheme.ord_one] at zero
  change Y.ord (J b) (t : Y) + C t = 0 at zero
  exact ⟨ne, by omega⟩

end Surfaces.Eff
