/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DominateBlowup
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.Topology.KrullDimension.Basic
import Mathlib.Tactic.ENatToNat

/-! # Principalization on regular surfaces -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace Order

namespace Surfaces.Eff.QuadraticTransform

universe u
variable {T : Scheme.{u}} [IsNoetherian T] [IsIntegral T] (I : T.IdealSheafData)

/-- A stalk generator extends locally, including when the stalk ideal is zero. -/
theorem badSet_closed : IsClosed (badSet I) := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  have pr : (I.stalkIdeal x).IsPrincipal := by
    by_contra h
    exact hx h
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ ⊤ from trivial)
  let U : T.affineOpens := ⟨V, hV⟩
  obtain ⟨a, ha⟩ := pr.principal
  have loc : ∃ W : T.affineOpens, x ∈ W.val ∧ ∃ b : Γ(T, W), I.ideal W = Ideal.span {b} := by
    by_cases e : a = 0
    · refine ⟨U, hxV, 0, ?_⟩
      simp only [Ideal.span_singleton_zero]
      apply (Ideal.map_eq_bot_iff_of_injective (f := (T.presheaf.germ U x hxV).hom)
        (germ_injective_of_isIntegral T x hxV)).mp
      rw [← I.stalkIdeal_eq_map U x hxV, ha, e, Ideal.span_singleton_eq_bot]
    obtain ⟨W, hxW, b, -, hb⟩ :=
      Scheme.IdealSheafData.exists_eq_span_singleton_of_map_germ_eq_span_singleton
        (I := I) U hxV (IsSMulRegular.of_ne_zero e) ((I.stalkIdeal_eq_map U x hxV).symm.trans ha)
    exact ⟨W, hxW, b, hb⟩
  obtain ⟨W, hxW, b, hb⟩ := loc
  refine ⟨W.val, ?_, W.val.isOpen, hxW⟩
  intro y hy bad
  apply bad
  rw [I.stalkIdeal_eq_map W y hy, hb, Ideal.map_span, Set.image_singleton]
  infer_instance

variable [IsRegular T]

omit [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsIntegral T] in
private theorem bad_coheight (dim : topologicalKrullDim T ≤ 2) (x : T) (hx : x ∈ badSet I) :
    coheight x = 2 := by
  have le : coheight x ≤ 2 := WithBot.coe_le_coe.mp
    ((TauCeti.coheight_le_topologicalKrullDim x).trans dim)
  by_contra ne
  have small : coheight x ≤ 1 := by
    have h := lt_of_le_of_ne le ne
    generalize coheight x = k at h ⊢
    enat_to_nat
    omega
  have : Ring.KrullDimLE 1 (T.presheaf.stalk x) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight]
    exact WithBot.coe_le_coe.mpr small
  have pir : IsPrincipalIdealRing (T.presheaf.stalk x) := by
    by_cases h : IsField (T.presheaf.stalk x)
    · exact h.isPrincipalIdealRing
    exact (IsDiscreteValuationRing.of_krullDimLE_one h).toIsPrincipalIdealRing
  exact hx (pir.principal _)

omit [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsIntegral T] in
private theorem bad_closed_point (dim : topologicalKrullDim T ≤ 2) (x : T)
    (hx : x ∈ badSet I) : IsClosed {x} := by
  apply isClosed_of_closure_subset
  intro y hy
  have le : y ≤ x := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
  change y = x
  by_contra ne
  have lt := coheight_add_one_le (show y < x from ⟨le, fun rev ↦ ne
    ((Scheme.le_iff_specializes.mp rev).antisymm (Scheme.le_iff_specializes.mp le)).eq⟩)
  rw [bad_coheight I dim x hx] at lt
  have bound : coheight y ≤ 2 := WithBot.coe_le_coe.mp
    ((TauCeti.coheight_le_topologicalKrullDim y).trans dim)
  exact (by norm_num : ¬ (2 : ℕ∞) + 1 ≤ 2) (lt.trans bound)

/-- The nonprincipal locus is a finite union of closed points. -/
theorem badSet_finite (dim : topologicalKrullDim T ≤ 2) : (badSet I).Finite := by
  obtain ⟨S, fin, cl, irr, eq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (badSet_closed I)
  rw [eq]
  refine fin.sUnion fun s hs ↦ ?_
  have g := (irr s hs).isGenericPoint_genericPoint (cl s hs)
  have mem : (irr s hs).genericPoint ∈ badSet I := by
    rw [eq]
    exact Set.mem_sUnion_of_mem g.mem hs
  rw [← g.def, (bad_closed_point I dim _ mem).closure_eq]
  exact Set.finite_singleton _

/-- A uniform bound exists because there are only finitely many base points. -/
theorem regular_initial_stage (dim : topologicalKrullDim T ≤ 2) : ∃ n, Stage I n := by
  have d : ∀ x ∈ badSet I, ringKrullDim (T.presheaf.stalk x) = 2 := by
    intro x hx
    rw [ringKrullDim_stalk_eq_coheight, bad_coheight I dim x hx]
    norm_num
  have ex : ∀ x : badSet I, ∃ n, Bound (I.stalkIdeal x.val) n := by
    intro x
    apply bounded (d x x.property).le
    intro h
    apply x.property
    rw [h]
    infer_instance
  choose n hn using ex
  let := (badSet_finite I dim).to_subtype
  obtain ⟨m, hm⟩ := (Set.finite_range n).bddAbove
  refine ⟨m, badSet_finite I dim, bad_closed_point I dim, fun _ _ ↦ inferInstance, d, ?_⟩
  intro x hx
  obtain ⟨a, J, eq, len⟩ := hn ⟨x, hx⟩
  have le : n ⟨x, hx⟩ ≤ m := hm ⟨_, rfl⟩
  exact ⟨a, J, eq, len.trans (Nat.cast_le.mpr le)⟩

/-- Principalize an arbitrary ideal sheaf on an integral regular surface. -/
theorem regular_principalize (dim : topologicalKrullDim T ≤ 2) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z) (q : Z ⟶ T),
      BlowupTower q ∧ ∀ z, ((I.comap q).stalkIdeal z).IsPrincipal := by
  obtain ⟨n, hn⟩ := regular_initial_stage I dim
  exact Stage.finish I BlowupTower.id (n := n) (by rw [Scheme.IdealSheafData.comap_id]; exact hn)

end Surfaces.Eff.QuadraticTransform
