/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.ReadEquiv
import OrderFive.Fourth
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction

/-! # Residue representatives of top cohomology functionals -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

open Surfaces.Eff.ProductTrace TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory
set_option backward.isDefEq.respectTransparency false

private local instance : S.Over (Spec (.of ell)) := ⟨sToBase⟩

variable {M : S.Modules} (f : Module.Dual ell (Cohomology M 2))

abbrev act (x : torusRing) := readEquiv.symm (fourth x)

def test (m : Γ(M, center)) : torusRing →+ ell where
  toFun x := f (rows.twice M cols (act x • m))
  map_zero' := by simp [act]
  map_add' := by
    intro x y
    rw [act, act, act, map_add fourth, readEquiv.symm.map_add, add_smul, map_add, map_add]

theorem test_scalar (m : Γ(M, center)) (c : ell) (a : k) (v : Lattice) :
    test f m (Tm (c • a) v) = c * test f m (Tm a v) := by
  change f (rows.twice M cols (act _ • m)) = c • f (rows.twice M cols (act _ • m))
  rw [← LinearMap.map_smul, base_smul_cohomology, ← twice_scalar, smul_smul, act,
    fourth_scalar, ← read_scalar, map_mul, RingEquiv.symm_apply_apply]

theorem test_side (i : Fin 4) (m : Γ(M, edge i)) (a : k) (v : Lattice)
    (h : 4 * loss i ≤ wt i v) :
    test f (ProductTrace.restrict M (toEdge i) m) (Tm a v) = 0 := by
  obtain ⟨r, hr⟩ := lift_pair (i - 1) i _ rfl (toEdge i) _ (fourth_side i a v h)
  have e := kills_edge M i (toEdge i) (r • m)
  have eq : act (Tm a v) = S.presheaf.map (homOfLE (toEdge i)).op r :=
    (readEquiv.symm_apply_eq.mpr hr.symm)
  change rows.twice M cols (M.presheaf.map _ (r • m)) = 0 at e
  rw [Scheme.Modules.map_smul, ← eq] at e
  exact (congrArg f e).trans (map_zero _)

theorem test_mul (m : Γ(M, center)) (r : Γ(S, center)) (x : torusRing) :
    test f (r • m) x = test f m (x * up (readEquiv r)) := by
  change f (rows.twice M cols (act x • r • m)) = f (rows.twice M cols (act _ • m))
  rw [smul_smul, act, act, fourth_mul, map_mul, RingEquiv.symm_apply_apply]

theorem test_add (m n : Γ(M, center)) (x : torusRing) :
    test f (m + n) x = test f m x + test f n x := by
  simp [test, smul_add]

variable [M.IsQuasicoherent]

theorem bounded (m : Γ(M, center)) (i : Fin 4) : Bounded (test f m) i := by
  have := Scheme.IsSeparated.of_isSeparated sToBase
  let := (S.presheaf.map (homOfLE (toEdge i)).op).hom.toAlgebra
  let _ : Module Γ(S, edge i) Γ(M, center) :=
    Module.compHom _ (algebraMap Γ(S, edge i) Γ(S, center))
  have : IsScalarTower Γ(S, edge i) Γ(S, center) Γ(M, center) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have bc := M.isBaseChange_sectionsRestrictionLinearMap ((affine (i - 1)).inf (affine i))
    center_affine (toEdge i) (fun _ ↦ rfl)
  refine bc.inductionOn m (motive := fun n ↦ Bounded (test f n) i)
    (fun n ↦ ⟨_, test_side f i n⟩) ?_ ?_
  · intro r n hn
    have eq : test f (r • n) =
        (test f n).comp (AddMonoidHom.mulRight (up (readEquiv r))) := by
      apply AddMonoidHom.ext
      intro x
      rw [AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply, test_mul]
    rw [eq]
    exact bounded_mul _ _ hn _
  · rintro n p ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨max a b, fun c v h ↦ ?_⟩
    rw [test_add, ha _ _ (max_le_iff.mp h).1, hb _ _ (max_le_iff.mp h).2, add_zero]

theorem exists_rep (m : Γ(M, center)) :
    ∃ y : B, ∀ x : torusRing, res (x.val * raw y) = test f m x := by
  obtain ⟨y, hy, e⟩ := represent _ (bounded f m) (test_scalar f m)
  have d : delta y = 0 := by
    refine invariant_of_repr ?_ hy e
    intro x
    have eq : fourth ⟨_, delta_mem x.property⟩ = 0 :=
      Subtype.ext (Subtype.ext (delta_five _))
    simp [test, act, eq]
  exact ⟨⟨⟨y, d⟩, hy⟩, e⟩

def rep (m : Γ(M, center)) : B := (exists_rep f m).choose

theorem spec (m : Γ(M, center)) (x : torusRing) :
    res (x.val * raw (rep f m)) = test f m x := (exists_rep f m).choose_spec x

theorem rep_chart (i : Fin 4) (m : Γ(M, U i)) :
    raw (rep f (ProductTrace.restrict M (center_le i) m)) ∈ Red61.Contraction.ring i := by
  let n := ProductTrace.restrict M (center_le i) m
  refine regular_of_repr (rep f n).property (rep f n).val.property (spec f n) i ?_
  intro j hj a v h
  have l : edge j ≤ U i := by
    rcases hj with rfl|rfl
    · exact inf_le_right
    · simp only [edge, add_sub_cancel_right]; exact inf_le_left
  have eq : n = ProductTrace.restrict M (toEdge j) (ProductTrace.restrict M l m) := by
    change _ = M.presheaf.map _ (M.presheaf.map _ _)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  change test f n _ = _
  rw [eq]
  exact test_side f j _ a v h

end
end Surfaces.Eff.OrderFive.Residue
