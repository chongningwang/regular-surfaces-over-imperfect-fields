/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GenericPencil
public import Surfaces.Eff.FiberCohomology

/-! # A genus bound from a closed fiber

Flat base change gives one global function on the generic fiber.
Semicontinuity preserves the upper bound on an open set. On this
set we may specialize to a closed point and apply semicontinuity in
degree one in the opposite direction.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

variable {k : Type u} [Field k] {X B : Scheme.{u}} [X.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsNormalScheme B]
  {g : X ⟶ B} [IsContraction g]

theorem fiberH_open (h : RegularSurface k X) (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k)) :
    ∃ U : B.Opens, genericPoint B ∈ U ∧ ∀ n m : ℕ,
      IsOpen ((U : Set B) ∩ {x | fiberH g n x < m}) := by
  have := h.integral
  have := valuation_stalk k B
  have := g.flat_of_isDominant_of_valuationRing
  have := Scheme.IsCurveOver.isNoetherian k B
  obtain ⟨U, hu, non, alg, _, _, comp⟩ := exists_affineOpen_isFractionRing (k := k) (X := B)
  let R := Γ(B, U)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hu⟩
  let j := hu.fromSpec
  let Z := Limits.pullback g j
  let i := Limits.pullback.fst g j
  let _ : Z.Over (Spec (.of R)) := ⟨Limits.pullback.snd g j⟩
  have sq : IsPullback i (Z ↘ Spec (.of R)) g j := IsPullback.of_hasPullback _ _
  have : IsProper (Z ↘ Spec (.of R)) := MorphismProperty.of_isPullback sq inferInstance
  have : IsAffineHom j := IsAffineHom.of_comp j (B ↘ Spec (.of k))
  have : IsAffineHom i := MorphismProperty.of_isPullback sq.flip inferInstance
  have w : i ≫ X ↘ Spec (.of k) = (Z ↘ Spec (.of R)) ≫ Spec.algebraMap k R := by
    rw [← base, ← Category.assoc, sq.w, Category.assoc]
    exact congrArg ((Z ↘ Spec (.of R)) ≫ ·) comp
  have fin := finite_over_affine h i w (unit Z)
  refine ⟨U, (genericPoint_specializes (Classical.arbitrary U).val).mem_open U.isOpen
    (Classical.arbitrary U).property, fun n m ↦ ?_⟩
  have upper := fiberH_upper sq fin n
  have op := j.isOpenEmbedding.isOpenMap _
    (upperSemicontinuous_iff_isOpen_preimage.mp upper m)
  change IsOpen (j '' (j ⁻¹' {x | fiberH g n x < m})) at op
  rw [Set.image_preimage_eq_inter_range, Set.inter_comm, hu.range_fromSpec] at op
  exact op

theorem generic_bound (h : RegularSurface k X)
    (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))
    (euler : ∀ b : B, IsClosed {b} → fiberH g 1 b = fiberH g 0 b) :
    fiberH g 1 (genericPoint B) ≤ 1 := by
  have := h.integral
  have := (generic_fiber_integral g).1
  let _ := g.fiberOverSpecResidueField (genericPoint B)
  have one : fiberH g 0 (genericPoint B) = 1 :=
    finrank_cohomology_zero_trivial_eq_one_of_surjective (B.residueField (genericPoint B))
      (generic_constants g).2
  have := LocallyOfFiniteType.jacobsonSpace (B ↘ Spec (.of k))
  obtain ⟨U, hu, op⟩ := fiberH_open h base
  have ne : ((U : Set B) ∩ {x | fiberH g 0 x < 2}).Nonempty :=
    ⟨_, hu, one.trans_lt (by decide)⟩
  obtain ⟨b, ⟨ub, hb⟩, cl⟩ := nonempty_inter_closedPoints ne (op 0 2).isLocallyClosed
  have small : fiberH g 1 b < 2 := (euler b cl).trans_lt hb
  exact Nat.le_of_lt_succ ((genericPoint_specializes b).mem_open (op 1 2) ⟨ub, small⟩).2

end Surfaces.Eff
