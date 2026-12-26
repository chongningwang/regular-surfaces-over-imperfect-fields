/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.BranchLocus
public import Surfaces.Eff.OrderScale
public import Surfaces.Eff.NormalizeField

/-! # Quadratic normalization from a local divisor class divisible by two -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff Matrix
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}

/-- Local form of the square-root input. The coefficients on the exceptional
curves are preserved on passing to the strictly local surface. -/
structure RootWitness (D : SchemeWeilDivisor A.X) where
  T : Scheme.{u}
  integral : IsIntegral T
  normal : IsNormalScheme T
  noeth : IsNoetherian T
  japanese : ∀ U : T.Opens, IsAffineOpen U → ∀ [Nonempty U], TauCeti.Ring.IsJapanese Γ(T, U)
  lift : CodimensionOnePoint A.X → CodimensionOnePoint T
  localDiv : SchemeWeilDivisor T
  support : ∀ j ∈ localDiv.support, ∃ i ∈ D.support, lift i = j
  injective : Set.InjOn lift (↑D.support)
  coeff : ∀ i ∈ D.support, localDiv (lift i) = D i
  half : SchemeWeilDivisor T
  b : T.functionField
  orders : let _ := integral; let _ := normal; let _ := noeth
           ∀ i : CodimensionOnePoint T, T.ord b (i : T) = localDiv i - 2 * half i

attribute [instance] RootWitness.integral RootWitness.normal RootWitness.noeth

variable {T : Scheme.{u}} [IsIntegral T] {b : T.functionField}

structure QuadraticCover (b : T.functionField) where
  Y : Scheme.{u}
  integral : IsIntegral Y
  normal : IsNormalScheme Y
  f : Y ⟶ T
  finite : IsFinite f
  dominant : IsDominant f
  basis : let _ := integral; let _ := dominant; let _ := f.functionFieldMap.hom.toAlgebra
          PowerBasis T.functionField Y.functionField
  dim : let _ := integral; let _ := dominant; let _ := f.functionFieldMap.hom.toAlgebra
        basis.dim = 2
  eq : let _ := integral; let _ := dominant; let _ := f.functionFieldMap.hom.toAlgebra
       basis.gen ^ 2 = f.functionFieldMap.hom b

namespace QuadraticCover

variable (c : QuadraticCover b)

instance : IsIntegral c.Y := c.integral
instance : IsNormalScheme c.Y := c.normal
instance : IsFinite c.f := c.finite
instance : IsDominant c.f := c.dominant

open Polynomial

theorem exists_of_nonpower
    (japanese : ∀ U : T.Opens, IsAffineOpen U → ∀ [Nonempty U], TauCeti.Ring.IsJapanese Γ(T, U))
    (nonpower : ∀ a : T.functionField, a ^ 2 ≠ b) : Nonempty (QuadraticCover b) := by
  let P := X ^ 2 - C b
  have irr : Irreducible P := irreducible_X_pow_sub_C_of_prime Nat.prime_two nonpower
  let _ : Fact (Irreducible P) := ⟨irr⟩
  let B := AdjoinRoot.powerBasis irr.ne_zero
  have dim : B.dim = 2 := (AdjoinRoot.powerBasis_dim _).trans (natDegree_X_pow_sub_C _)
  have pow : algebraMap T.functionField (AdjoinRoot P) b = B.gen ^ 2 :=
    (root_X_pow_sub_C_pow 2 b).symm
  have := Module.finite_of_finrank_pos (R := T.functionField) (M := AdjoinRoot P)
    (by rw [B.finrank, dim]; exact Nat.zero_lt_two)
  let g := fieldPoint T (AdjoinRoot P)
  let f := g.fromNormalization
  have : IsFinite f := isFinite_fromNormalization_of_isJapanese (Y := T) (AdjoinRoot P) japanese
  have : IsDominant f := fieldNormalization_dominant T (AdjoinRoot P)
  have : IsNormalScheme g.normalization :=
    isNormalScheme_normalization_of_field (K := AdjoinRoot P) g
  obtain ⟨e, comm⟩ := normalization_equiv T (AdjoinRoot P)
  let _ := f.functionFieldMap.hom.toAlgebra
  let j : g.normalization.functionField ≃ₐ[T.functionField] AdjoinRoot P :=
    AlgEquiv.ofRingEquiv (f := e) comm
  refine ⟨g.normalization, inferInstance, inferInstance, f, inferInstance, inferInstance,
    B.map j.symm, dim, ?_⟩
  change (j.symm B.gen) ^ 2 = algebraMap T.functionField g.normalization.functionField b
  rw [← map_pow, ← pow, j.symm.commutes]

end QuadraticCover

variable {D : SchemeWeilDivisor A.X}

theorem RootWitness.cover (w : RootWitness (A := A) D) (one : ∃ i, D i = 1) :
    Nonempty (QuadraticCover w.b) := by
  apply QuadraticCover.exists_of_nonpower w.japanese
  obtain ⟨i, hi⟩ := one
  have h := w.orders (w.lift i)
  rw [w.coeff i (by simp [hi]), hi] at h
  intro a eq
  rw [← eq, Scheme.ord_pow, Nat.cast_ofNat] at h
  omega

/-- At a prime over a component of coefficient one the order multiplier is even. -/
theorem RootWitness.ramification (w : RootWitness (A := A) D) (V : QuadraticCover w.b)
    [IsNoetherian V.Y] {i : CodimensionOnePoint A.X} (one : D i = 1)
    (j : CodimensionOnePoint V.Y) (over : V.f j = w.lift i) :
    ∃ e : ℤ, 0 < e ∧ Even e ∧ ∀ z : w.T.functionField,
      V.Y.ord (V.f.functionFieldMap.hom z) (j : V.Y) =
        e * w.T.ord z (w.lift i : w.T) := by
  obtain ⟨e, pos, scale⟩ := order_scale V.f j (w.lift i) over
  refine ⟨e, pos, ?_, scale⟩
  let _ := V.f.functionFieldMap.hom.toAlgebra
  have h := scale w.b
  rw [← V.eq, Scheme.ord_pow, Nat.cast_ofNat, w.orders, w.coeff i (by simp [one]), one] at h
  exact ⟨V.Y.ord V.basis.gen (j : V.Y) + e * w.half (w.lift i), by linarith⟩

end Surfaces.Geonormal.PointSequence
