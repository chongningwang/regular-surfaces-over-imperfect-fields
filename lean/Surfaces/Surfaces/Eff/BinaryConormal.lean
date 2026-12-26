/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Scaling
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! # The conormal generator of the first binary chart over any test algebra -/

@[expose] public noncomputable section

namespace Surfaces.Eff.Binary

open MvPolynomial
universe u

namespace Hypersurface

variable {A : Type u} [CommRing A] (f : A)

abbrev ideal := Ideal.span ({f} : Set A)

def generator : (ideal f).Cotangent :=
  (ideal f).toCotangent ⟨f, Ideal.mem_span_singleton_self f⟩

/-- Multiplication by the equation identifies the quotient with I/I². -/
def conormal (hf : IsLeftRegular f) :
    (A ⧸ ideal f) ≃ₗ[A ⧸ ideal f] (ideal f).Cotangent := by
  let g := LinearMap.toSpanSingleton (A ⧸ ideal f) (ideal f).Cotangent (generator f)
  have eval (x : A) : g (Ideal.Quotient.mk (ideal f) x) =
      (ideal f).toCotangent ⟨x * f, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f)⟩ := by
    change algebraMap A (A ⧸ ideal f) x • generator f = _
    rw [IsScalarTower.algebraMap_smul, generator, ← map_smul]
    rfl
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero g).mpr
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [eval, Ideal.toCotangent_eq_zero, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    rintro ⟨y, hy⟩
    exact ⟨y, hf (by simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using hy)⟩
  · intro c
    obtain ⟨⟨x, hx⟩, rfl⟩ := (ideal f).toCotangent_surjective c
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    refine ⟨Ideal.Quotient.mk _ y, ?_⟩
    rw [eval]
    exact congrArg _ (Subtype.ext (mul_comm y f))

@[simp] theorem conormal_one (hf : IsLeftRegular f) :
    conormal f hf 1 = generator f := one_smul (A ⧸ ideal f) (generator f)

end Hypersurface

variable {k : Type u} [CommRing k] (D : Binary k)
  (R : Type u) [CommRing R] [Algebra k R]

abbrev Plane (R : Type u) [CommRing R] := MvPolynomial (Fin 2) R

/-- Use variable zero for y so the equation is monic in the first variable. -/
def relationPoly : Plane R :=
  X 0 ^ D.r - (C (algebraMap k R D.a) * X 1 ^ D.e + C (algebraMap k R D.b))

theorem relation_regular : IsLeftRegular (D.relationPoly R) := by
  let e := finSuccEquiv R 1
  have h : (e (D.relationPoly R)).Monic := by
    have hc (t : R) : finSuccEquiv R 1 (C t) = Polynomial.C (C t) := by
      simp [finSuccEquiv_apply]
    simp only [relationPoly, map_sub, map_pow, map_add, map_mul, e, finSuccEquiv_X_zero,
      hc, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, finSuccEquiv_X_succ]
    rw [← map_pow, ← map_mul, ← map_add]
    exact Polynomial.monic_X_pow_sub_C _ D.pos.ne'
  intro x y he
  apply e.injective
  apply h.isRegular.left
  simpa only [map_mul] using congrArg e he

/-- The conormal line of the first chart, trivialized by the equation. -/
def conormalFrame :
    (Plane R ⧸ Hypersurface.ideal (D.relationPoly R)) ≃ₗ[Plane R ⧸
      Hypersurface.ideal (D.relationPoly R)] (Hypersurface.ideal (D.relationPoly R)).Cotangent :=
  Hypersurface.conormal _ (D.relation_regular R)

variable {R}

/-- The polynomial cuts out precisely the pairs defining points of the binary chart. -/
theorem relation_iff (x y : R) :
    eval ![y, x] (D.relationPoly R) = 0 ↔ y ^ D.r = Polynomial.aeval x (D.branch 0) := by
  simp [relationPoly, sub_eq_zero]

theorem relation_point (f : D.Chart 0 →ₐ[k] R) :
    eval ![f (D.y 0), f (D.x 0)] (D.relationPoly R) = 0 :=
  (D.relation_iff _ _).mpr (D.relation 0 f)

end Surfaces.Eff.Binary
