/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CubicPoints

public import TauCeti.AlgebraicGeometry.Frobenius.Iterate

/-! # Frobenius of a prime-field cubic over the parameter field -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj


namespace Elliptic

variable {k : Type} [Field k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

variable {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) (f : ZMod p →+* k)

private theorem raised [CharP R p] {P : Fin 3 → R} (h : (coeff (W.map f) R).Equation P) :
    (coeff (W.map f) R).Equation (fun i ↦ P i ^ p) := by
  let g := (algebraMap k R).comp f
  have e : (frobenius R p).comp g = g := Subsingleton.elim _ _
  have q : (W.toProjective.map ((frobenius R p).comp g)).Equation
      (fun i ↦ P i ^ p) := h.map (frobenius R p)
  rw [e] at q
  exact q

/-- Raise homogeneous coordinates to the p-th power while keeping the new base fixed. -/
theorem power_map :
    ∃ F : model (W.map f) ⟶ model (W.map f),
      ∀ {R : Type} [CommRing R] [IsLocalRing R] [Algebra k R]
        {a : SpecOver k R ⟶ model (W.map f)} {P}, At a P → At (a ≫ F) (fun i ↦ P i ^ p) := by
  have card : Nat.card (ZMod p) = p ^ 1 := by simp [Nat.card_eq_fintype_card, ZMod.card]
  let b := W.projModelBaseChange f
  let u := Scheme.qPowerFrobenius (ZMod p) W.projModelOver 1 card
  let sq := W.isPullback_projModelBaseChange f
  have w : (b ≫ u) ≫ W.projModelOver =
      (W.map f).projModelOver ≫ Spec.map (CommRingCat.ofHom f) := by
    rw [Category.assoc, Scheme.qPowerFrobenius_over]
    exact sq.w
  let F := sq.lift _ _ w
  refine ⟨Over.homMk F (sq.lift_snd ..), ?_⟩
  intro R _ _ _ a P ha
  have := charP_of_injective_ringHom ((algebraMap k R).comp f).injective p
  obtain ⟨h, i, hi, e⟩ := ha
  refine ⟨raised W f h, i, hi.pow p, ?_⟩
  change (a.left : Spec (.of R) ⟶ (W.map f).projModel) ≫ F = _
  apply sq.hom_ext
  · rw [Category.assoc, show F ≫ W.projModelBaseChange f = b ≫ u from sq.lift_fst .., e]
    unfold b u
    refine (Category.assoc ((W.map f).projModelPoint (algebraMap k R) h hi) b u).symm.trans ?_
    refine (congrArg (· ≫ u) (W.projModelPoint_projModelBaseChange f (hP := h) hi)).trans
      (Eq.trans ?_ (W.projModelPoint_projModelBaseChange f (hP := raised W f h)
        (P := fun i ↦ P i ^ p) (i := i) (hi.pow p)).symm)
    let g := (algebraMap k R).comp f
    unfold u
    rw [← Scheme.qPowerFrobenius_naturality (ZMod p) (Spec.map (CommRingCat.ofHom g)),
      Scheme.qPowerFrobenius_eq_iterated, ← Scheme.Spec_map_iterateFrobenius]
    rw [WeierstrassCurve.SpecMap_projModelPoint]
    rw [WeierstrassCurve.projModelPoint_eq_projModelPoint_iff]
    refine ⟨Subsingleton.elim _ _, 1, ?_⟩
    rw [one_smul]
    exact funext fun j ↦ iterateFrobenius_one_apply ..
  · rw [Category.assoc, show F ≫ (W.map f).projModelOver = _ from sq.lift_snd ..]
    exact (Over.w a).trans ((W.map f).projModelPoint_projModelOver _ _ _).symm

end Elliptic

end Surfaces.Eff
