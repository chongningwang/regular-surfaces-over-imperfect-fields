/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryVolume

/-! # Adjunction on the first affine chart of a binary cover

Trivialize the ambient determinant by dx ∧ dy. In these coordinates the adjunction
line is Hom(I/I², P/I). Pullback of the standard generator along a map preserving
the equation is determined by evaluating on the transformed conormal class.
-/

@[expose] public noncomputable section

namespace Surfaces.Eff.Binary

open MvPolynomial Hypersurface Plane
universe u

variable {k : Type u} [CommRing k] (D : Binary k) (R : Type u) [CommRing R] [Algebra k R]

abbrev coordinateRing := Plane R ⧸ ideal (D.relationPoly R)

abbrev AdjunctionLine :=
  (ideal (D.relationPoly R)).Cotangent →ₗ[D.coordinateRing R] D.coordinateRing R

/-- The symbol (dx ∧ dy) ⊗ [f]ᵛ in volume coordinates. -/
def symbol : D.AdjunctionLine R := (D.conormalFrame R).symm.toLinearMap

@[simp] theorem symbol_generator :
    D.symbol R (generator (D.relationPoly R)) = 1 := by
  exact (D.conormalFrame R).symm_apply_eq.mpr (conormal_one _ _).symm

theorem symbol_expansion (l : D.AdjunctionLine R) :
    l = l (generator (D.relationPoly R)) • D.symbol R := by
  apply LinearMap.ext
  intro c
  obtain ⟨z, rfl⟩ := (D.conormalFrame R).surjective c
  have eq : D.conormalFrame R z = z • generator (D.relationPoly R) := rfl
  rw [eq, map_smul, LinearMap.smul_apply, map_smul, symbol_generator, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

variable {R}

theorem diagonal_relation (a b : Rˣ) (ha : a ^ D.e = 1) (hb : b ^ D.r = 1) :
    diagonal a b (D.relationPoly R) = D.relationPoly R := by
  simp only [relationPoly, map_sub, map_pow, map_add, map_mul, diagonal_x, diagonal_y,
    diagonal_c, mul_pow]
  simp only [← map_pow, ← Units.val_pow_eq_pow_val, ha, hb, Units.val_one, map_one, one_mul]

variable {D} {g : Plane R →ₐ[R] Plane R}

theorem preserves_ideal (h : g (D.relationPoly R) = D.relationPoly R) :
    ideal (D.relationPoly R) ≤ (ideal (D.relationPoly R)).comap g := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, h]
  exact Ideal.mem_span_singleton_self _

theorem conormal_fixed (h : g (D.relationPoly R) = D.relationPoly R) :
    Ideal.mapCotangent _ _ g (preserves_ideal h) (generator (D.relationPoly R)) =
      generator (D.relationPoly R) := by
  unfold generator
  rw [Ideal.mapCotangent_toCotangent]
  exact congrArg _ (Subtype.ext h)

/-- A pullback of the symbol must send the pulled-back relation to d(gx) ∧ d(gy). -/
def PullsSymbol (h : g (D.relationPoly R) = D.relationPoly R) (l : D.AdjunctionLine R) : Prop :=
  l (Ideal.mapCotangent _ _ g (preserves_ideal h) (generator (D.relationPoly R))) =
    Ideal.Quotient.mk _ (coefficient R (wedge (g (X 1)) (g (X 0))))

/-- Pullback in the determinant line for a lift fixing the hypersurface equation. -/
def pulledSymbol (_h : g (D.relationPoly R) = D.relationPoly R) : D.AdjunctionLine R :=
  Ideal.Quotient.mk (ideal (D.relationPoly R))
    (coefficient R (wedge (g (X 1)) (g (X 0)))) • D.symbol R

theorem pullsSymbol_iff (h : g (D.relationPoly R) = D.relationPoly R)
    (l : D.AdjunctionLine R) : PullsSymbol h l ↔ l = pulledSymbol h := by
  rw [PullsSymbol, conormal_fixed h, pulledSymbol]
  constructor
  · intro e
    exact (D.symbol_expansion R l).trans (by rw [e])
  · intro e
    rw [e, LinearMap.smul_apply, symbol_generator, smul_eq_mul, mul_one]

theorem diagonal_symbol (a b : Rˣ) (ha : a ^ D.e = 1) (hb : b ^ D.r = 1) :
    pulledSymbol (D.diagonal_relation a b ha hb) =
      Ideal.Quotient.mk (ideal (D.relationPoly R)) (C (a * b).val) • D.symbol R := by
  rw [pulledSymbol, diagonal_volume, map_smul, coefficient_volume, smul_eq_mul, mul_one]

namespace Scaling

variable {n : ℕ} (w : D.Scaling n)

/-- The polynomial lift induces the existing action on the first chart. -/
theorem eval_move {s : Rˣ} (hs : s ^ n = 1) (f : D.Chart 0 →ₐ[k] R) (p : Plane R) :
    eval ![f (D.y 0), f (D.x 0)] (diagonal (w.α 0 s) (w.β 0 s) p) =
    eval ![w.move 0 s hs f (D.y 0), w.move 0 s hs f (D.x 0)] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- The transported generator is uniquely determined and has weight one. -/
theorem symbol_character {s : Rˣ} (hs : s ^ n = 1) (l : D.AdjunctionLine R) :
    PullsSymbol (D.diagonal_relation (w.α 0 s) (w.β 0 s)
      (by simpa [α] using (w.powers hs).1) (by simpa [β] using (w.powers hs).2)) l ↔
    l = Ideal.Quotient.mk (ideal (D.relationPoly R)) (C s.val) • D.symbol R := by
  rw [pullsSymbol_iff, diagonal_symbol _ _ (by simpa [α] using (w.powers hs).1)
    (by simpa [β] using (w.powers hs).2), w.determinant]

end Scaling

end Surfaces.Eff.Binary
