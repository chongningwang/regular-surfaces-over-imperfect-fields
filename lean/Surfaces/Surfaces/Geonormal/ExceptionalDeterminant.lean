/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.TowerGram
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Local contributions to the exceptional determinant in Lemma 7.3(5) -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff Matrix
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}

variable {Z : Scheme.{u}} (μ : A.X ⟶ Z)
open Exceptional Scheme.IdealSheafData

abbrev imagePoint (i : Vertex μ) : Z := μ (i.val : A.X)

def exceptionalGram : Matrix (Vertex μ) (Vertex μ) ℤ :=
  Matrix.of fun i j ↦ A.regular.entry i.val j.val

private theorem overPoint (i : Vertex μ) {x : A.X} (mem : x ∈ (prime i.val).support) :
    μ x = imagePoint μ i := by
  change x ∈ ((prime i.val).support : Set A.X) at mem
  rw [prime, coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk] at mem
  have h := (specializes_iff_mem_closure.mpr mem).map μ.continuous
  rw [specializes_iff_mem_closure, i.property.closure_eq] at h
  exact h

theorem separateBlocks (i j : Vertex μ) (ne : imagePoint μ i ≠ imagePoint μ j) :
    exceptionalGram μ i j = 0 := by
  have diff : i.val ≠ j.val := fun h ↦ ne (congrArg _ (Subtype.ext h))
  obtain ⟨-, nn, meet⟩ := A.regular.entry_incidence diff
  refine le_antisymm (le_of_not_gt fun pos ↦ ?_) nn
  obtain ⟨x, hx⟩ := meet.mp pos
  have hi : (prime i.val).subschemeι x ∈ ((prime i.val).support : Set A.X) := by
    rw [← range_subschemeι]
    exact Set.mem_range_self x
  exact ne ((overPoint μ i hi).symm.trans (overPoint μ j hx))

variable [IsModification μ]

local instance vertexFinite : Fintype (Vertex μ) := (finite_exceptional A.regular μ).fintype


open scoped Classical in
def exceptionalDet : ℕ := (exceptionalGram μ).det.natAbs

open scoped Classical in
def pointDet (z : Z) : ℕ :=
  ((exceptionalGram μ).toSquareBlock (imagePoint μ) z).det.natAbs

open scoped Classical in
def centresOfResolution : Finset Z := Finset.univ.image (imagePoint μ)

private theorem blockProduct {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (M : Matrix ι ι ℤ) (f : ι → α) (off : ∀ i j, f i ≠ f j → M i j = 0) :
    M.det.natAbs = ∏ z ∈ Finset.univ.image f, (M.toSquareBlock f z).det.natAbs := by
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  have block : M.BlockTriangular f := fun i j h ↦ off i j h.ne'
  rw [block.det, Int.natAbs_prod]

open scoped Classical in
theorem determinantProduct :
    exceptionalDet μ = ∏ z ∈ centresOfResolution μ, pointDet μ z :=
  blockProduct _ _ (separateBlocks μ)

open scoped Classical in
/-- Local outputs of Corollary 6.4. One point has prime-to-p factor two. -/
structure LocalDiscriminants (p : ℕ) where
  special : Z
  occupied : special ∈ centresOfResolution μ
  exponent : Z → ℕ
  local_eq : ∀ z ∈ centresOfResolution μ,
    pointDet μ z = (if special = z then 2 else 1) * p ^ exponent z

variable {μ} {p : ℕ}

def LocalDiscriminants.total (d : LocalDiscriminants μ p) :=
  ∑ z ∈ centresOfResolution μ, d.exponent z

open scoped Classical in
theorem LocalDiscriminants.determinant (d : LocalDiscriminants μ p) :
    exceptionalDet μ = 2 * p ^ d.total := by
  rw [determinantProduct, Finset.prod_congr rfl d.local_eq, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_ite_eq, ite_eq_left d.occupied]
  rfl

open scoped Classical in
theorem exceptionalReindex (v : Fin n ≃ Vertex μ) :
    (Matrix.of fun i j ↦ A.regular.pairing (primeDiv (v i).val)
      (primeDiv (v j).val)).det.natAbs = exceptionalDet μ := by
  have eq : (Matrix.of fun i j ↦ A.regular.pairing (primeDiv (v i).val)
      (primeDiv (v j).val)) = (exceptionalGram μ).submatrix v v := by
    ext i j
    exact row_prime _ _ _
  rw [eq, det_submatrix_equiv_self]
  rfl

end Surfaces.Geonormal.PointSequence
