/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

import all Surfaces.Geonormal.RankTwoGenus
import all Surfaces.Geonormal.PowerSeriesPresentation
public import Surfaces.Geonormal.RankTwoGenus
public import Surfaces.Geonormal.FirstGradedPiece
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Excluding a formal double crossing by differentials on the punctured spectrum -/

public section
noncomputable section
namespace Surfaces.Geonormal.Taylor

open IsLocalRing MvPowerSeries RankTwo

open scoped TensorProduct

/-- The fibers of the differential module away from the closed point have rank at most two. -/
def PuncturedDifferentialBound (K R : Type*) [Field K] [CommRing R] [Algebra K R]
    [IsLocalRing R] : Prop :=
  ∀ (P : Ideal R) [P.IsPrime], P ≠ maximalIdeal R →
    Module.rank P.ResidueField (P.ResidueField ⊗[R] KaehlerDifferential K R) ≤ 2

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R] [IsLocalRing R]

omit [IsLocalRing R] in
set_option backward.isDefEq.respectTransparency false in
/-- Test independence in a fiber by linear forms with values in a domain over the base. -/
private theorem fiber_independent (L : Type*) [Field L] {B M : Type*} [CommRing B] [IsDomain B]
    [Algebra R B]
    [Algebra B L] [IsFractionRing B L]
    [AddCommGroup M] [Module R M] (P : Ideal R) [P.IsPrime]
    (ker : P = RingHom.ker (algebraMap R B)) (v : Unit ⊕ Fin 2 → M)
    (dual : ∀ i, ∃ l : M →ₗ[R] B, ∀ j, l (v j) = if j = i then 1 else 0) :
    LinearIndependent P.ResidueField (fun i ↦ (1 : P.ResidueField) ⊗ₜ[R] v i) := by
  let ι := algebraMap B L
  let g := ι.comp (algebraMap R B)
  have inj := IsFractionRing.injective B L
  have eq : P = RingHom.ker g := by
    rw [ker]
    ext a
    simp only [RingHom.mem_ker, g, RingHom.comp_apply, ι, map_eq_zero_iff _ inj]
  have units : P.primeCompl ≤ Submonoid.comap g (IsUnit.submonoid L) := by
    intro a ha
    change IsUnit (g a)
    rw [isUnit_iff_ne_zero, ne_eq, ← RingHom.mem_ker, ← eq]
    exact ha
  let h := Ideal.ResidueField.lift P g eq.le units
  let := g.toAlgebra
  let := h.toAlgebra
  have tower : IsScalarTower R P.ResidueField L :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a ↦
      (Ideal.ResidueField.lift_algebraMap P g eq.le units a).symm)
  have tower' : IsScalarTower R B L := IsScalarTower.of_algebraMap_eq' rfl
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  obtain ⟨l, hl⟩ := dual i
  let u := (IsScalarTower.toAlgHom R B L).toLinearMap
  have hh := congrArg ((u.comp l).liftBaseChange P.ResidueField) ha
  simp only [map_sum, map_smul, LinearMap.liftBaseChange_tmul, one_smul,
    LinearMap.comp_apply, hl, u, AlgHom.toLinearMap_apply, apply_ite, map_one, map_zero,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hh
  exact (smul_eq_zero.mp hh).resolve_right one_ne_zero

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a partial derivative to the axis and descend it through the presentation. -/
private theorem descend_partial (φ : A K →ₐ[K] Hat R) (onto : Function.Surjective φ)
    (q : A K →ₐ[K] PowerSeries K) (f : R →ₐ[K] PowerSeries K)
    (compat : ∀ r b, algebraMap R (Hat R) r = φ b → f r = q b)
    (D : Derivation K (A K) (A K)) (kill : ∀ b ∈ RingHom.ker φ, q (D b) = 0) :
    let := f.toRingHom.toAlgebra
    ∃ d : Derivation K R (PowerSeries K),
      ∀ r b, algebraMap R (Hat R) r = φ b → d r = q (D b) := by
  let := f.toRingHom.toAlgebra
  choose l hl using fun r : R ↦ onto (algebraMap R (Hat R) r)
  let g := fun r ↦ q (D (l r))
  have val (r b) (h : algebraMap R (Hat R) r = φ b) : g r = q (D b) := by
    have hh := kill (l r - b) (by rw [RingHom.mem_ker, map_sub, hl, h, sub_self])
    rw [map_sub, map_sub] at hh
    exact sub_eq_zero.mp hh
  refine ⟨Derivation.mk (LinearMap.mk (AddHom.mk g ?_) ?_) ?_ ?_, val⟩
  · intro a b
    rw [val (a + b) (l a + l b) (by rw [map_add, map_add, hl, hl]), map_add, map_add]
  · intro a b
    change g (a • b) = a • g b
    rw [val (a • b) (a • l b) (by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K R (Hat R) a,
        map_smul, hl, Algebra.smul_def]), D.map_smul, map_smul]
  · change g 1 = 0
    rw [val 1 1 (by simp), D.map_one_eq_zero, map_zero]
  · intro a b
    change g (a * b) = a • g b + b • g a
    rw [val (a * b) (l a * l b) (by rw [map_mul, map_mul, hl, hl]), D.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
    change _ = f a * g b + f b * g a
    rw [compat a _ (hl a).symm, compat b _ (hl b).symm]

set_option backward.isDefEq.respectTransparency false in
/-- A formal double crossing gives three independent partial derivatives along
the parameter axis, contradicting the differential bound away from the closed point. -/
theorem PuncturedDifferentialBound.exclude_node (rel : PuncturedDifferentialBound K R)
    (φ : A K →ₐ[K] Hat R) (onto : Function.Surjective φ)
    (w : Unit ⊕ Fin 2 → R) (lifts : ∀ i, algebraMap R (Hat R) (w i) = φ (X i))
    (ht : w (.inl ()) ∈ maximalIdeal R)
    {F : A K} (ker : RingHom.ker φ = Ideal.span {F})
    (e : A K ≃ₐ[K] A K) (fixes : e t = t) (eq : e F = x * y) : False := by
  let q := (axis (K := K) (ι := Fin 2)).comp e.toAlgHom
  have fac : F = e.symm x * e.symm y := by rw [← map_mul, ← eq, e.symm_apply_apply]
  have qx : q (e.symm x) = 0 := by
    simp [q, x, axis_X]
  have qy : q (e.symm y) = 0 := by
    simp [q, y, axis_X]
  have le : RingHom.ker φ.toRingHom ≤ RingHom.ker q.toRingHom := by
    change RingHom.ker φ ≤ RingHom.ker q
    rw [ker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, fac, map_mul, qx, zero_mul]
  let f := (φ.liftOfSurjective onto q le).comp (IsScalarTower.toAlgHom K R (Hat R))
  have compat (r b) (h : algebraMap R (Hat R) r = φ b) : f r = q b := by
    change φ.liftOfSurjective onto q le (algebraMap R (Hat R) r) = _
    rw [h, AlgHom.liftOfSurjective_apply]
  have ne : RingHom.ker f ≠ maximalIdeal R := by
    intro h
    rw [← h, RingHom.mem_ker, compat _ _ (lifts _)] at ht
    change axis (e t) = 0 at ht
    rw [fixes, t, axis_parameter] at ht
    exact PowerSeries.X_ne_zero ht
  let := f.toRingHom.toAlgebra
  have tower : IsScalarTower K R (PowerSeries K) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a ↦ (f.commutes a).symm)
  have prime := RingHom.ker_isPrime f
  have bound := rel (RingHom.ker f) ne
  suffices li : LinearIndependent (RingHom.ker f).ResidueField
      (fun i ↦ (1 : (RingHom.ker f).ResidueField) ⊗ₜ[R] KaehlerDifferential.D K R (w i)) by
    have bad := li.cardinal_lift_le_rank.trans (Cardinal.lift_le.mpr bound)
    norm_num [Cardinal.mk_fintype] at bad
  apply fiber_independent (FractionRing (PowerSeries K)) (B := PowerSeries K)
    (RingHom.ker f) rfl
    (fun j ↦ KaehlerDifferential.D K R (w j))
  intro i
  let D := pderiv (R := K) i
  have kill (b) (hb : b ∈ RingHom.ker φ) : q (D b) = 0 := by
    rw [ker, Ideal.mem_span_singleton, fac] at hb
    obtain ⟨c, rfl⟩ := hb
    simp only [D.leibniz, smul_eq_mul, map_add, map_mul, qx, qy, zero_mul, mul_zero, add_zero]
  obtain ⟨d, hd⟩ := descend_partial φ onto q f compat D kill
  have val (j) : d (w j) = if j = i then 1 else 0 := by
    rw [hd _ _ (lifts j)]
    by_cases h : j = i
    · subst j
      simp [D, pderiv_X_self]
    · simp [D, h, pderiv_X_of_ne]
  refine ⟨d.liftKaehlerDifferential, fun j ↦ ?_⟩
  rw [Derivation.liftKaehlerDifferential_comp_D, val]

end Surfaces.Geonormal.Taylor
