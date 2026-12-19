/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Local.ConormalPair
public import Surfaces.Red.Models.Local.ChartSquare

/-! # Two local equations covering the exceptional curve -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}}

open RegularSurface Serre Ample

variable {V : X.Opens} {k : Type u} [Field k] [X.Over (Spec (.of k))]

theorem untwist (F L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (n : ℕ)
    (z : Γ((product F (power L n)).obj, ⊤)) (le : V ≤ L.obj.nonvanishingLocus s) :
    let _ := (product F (power L n)).property
    ∃ t : Γ(F.obj, V), V ⊓ (product F (power L n)).obj.nonvanishingLocus z ≤
      F.obj.nonvanishingLocus t := by
  intro inv
  let e := L.obj.presheaf.map V.leTop.op s
  have gen : V ≤ L.obj.nonvanishingLocus e := by
    rw [show e = _ from rfl, nonvanishingLocus_map]
    exact le_inf le_rfl le
  let M := product F (power L n)
  obtain ⟨t, ht⟩ := (bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus
    F.obj e gen n).2 (M.obj.presheaf.map V.leTop.op z)
  refine ⟨t, ?_⟩
  rw [← nonvanishingLocus_map V.leTop z, ← ht]
  exact (tensor_locus F (power L n) (tensorPowSection e n) t).le.trans inf_le_left

theorem chart_pair (h : RegularSurface k X) {i : CodimensionOnePoint X}
    (first : (prime i).IsExceptionalCurveOfFirstKind) (chart : SupportingChart h i V) :
    let _ := first.isEffectiveCartier.isInvertible_sheaf
    let I := prime i
    ∃ a b : Γ(I.sheaf, V), (I.support : Set X) ⊆
      (I.sheaf.nonvanishingLocus a ⊔ I.sheaf.nonvanishingLocus b : X.Opens) := by
  let I := prime i
  let E : InvertibleSheaf X := ⟨I.sheaf, first.isEffectiveCartier.isInvertible_sheaf⟩
  have eqE : mk E = mk first.isEffectiveCartier.toInvertibleSheaf :=
    mk_eq_mk_iff.mpr ⟨eqToIso first.isEffectiveCartier.toInvertibleSheaf_obj.symm⟩
  obtain ⟨H, d, m, L, s, amp, hd, md, zero, rep, loc, inside⟩ := chart
  obtain ⟨N, bound⟩ := eventually_atTop.mp (h.middle_vanishing H amp)
  let n := N + 1
  have pos : 0 < n := Nat.succ_pos N
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at md)
  have big : N ≤ n * m := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hm)
  have lt : 1 < n * m * d := by
    rw [mul_assoc]
    exact md.trans_le (Nat.le_mul_of_pos_left _ pos)
  let D := (n * m) • (H + d • Finsupp.single i 1)
  have pow : mk (power L n) = h.line D := by
    rw [power_mk, rep, ← h.line_nsmul, smul_smul]
  have triv := (h.supporting_sections first zero (bound _ big) 0 (by omega)
    (power L n) (by rw [zero_smul, sub_zero]; exact pow)).2.2 rfl
  let M := product E (power L n)
  have eq : mk M = h.line (D - (1 : ℕ) • Finsupp.single i 1) := by
    have e := h.line_add (D - Finsupp.single i 1) (Finsupp.single i 1)
    rw [sub_add_cancel, h.line_prime] at e
    rw [one_smul, product_mk, pow, e, mul_comm, eqE, inv_mul_cancel_right]
  have sur := (h.supporting_sections first zero (bound _ big) 1 lt M eq).1
  have pair : HasPair ((InvertibleSheaf.pullback I.subschemeι).obj M) := by
    apply (conormal_pair I first).congr
    rw [← pullback_mk, ← pullback_mk, product_mk, eqE, pullback_mul, pullback_mk,
      pullback_mk, triv, mul_one]
  obtain ⟨u, v, cover⟩ := lift_pair I M pair sur
  obtain ⟨a, ha⟩ := untwist E L s n u loc.le
  obtain ⟨b, hb⟩ := untwist E L s n v loc.le
  refine ⟨a, b, fun x hx ↦ ?_⟩
  exact (cover hx).imp (fun p ↦ ha ⟨inside hx, p⟩) (fun p ↦ hb ⟨inside hx, p⟩)

end Surfaces.Red.LinearSystem
