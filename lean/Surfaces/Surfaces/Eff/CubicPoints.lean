/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DiagonalElliptic

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.Points

/-! # Projective coordinates on elliptic curves over test rings -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj


namespace Elliptic

variable {k : Type} [Field k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

noncomputable abbrev model (W : WeierstrassCurve k) := Over.mk W.projModelOver

abbrev coeff (W : WeierstrassCurve k) (R : Type) [CommRing R] [Algebra k R] :=
  W.toProjective.map (algebraMap k R)

variable {W : WeierstrassCurve k} {a b : SpecOver k R ⟶ model W}
  {P Q : Fin 3 → R}

/-- A homogeneous representative with at least one unit coordinate. -/
@[expose] def At (a : SpecOver k R ⟶ model W) (P : Fin 3 → R) : Prop :=
  ∃ (h : (coeff W R).Equation P) (i : Fin 3) (hi : IsUnit (P i)),
    a.left = W.projModelPoint (algebraMap k R) h hi

theorem At.exists_point (h : (coeff W R).Equation P) {i : Fin 3} (hi : IsUnit (P i)) :
    ∃ a : SpecOver k R ⟶ model W, At a P :=
  ⟨Over.homMk _ (W.projModelPoint_projModelOver (algebraMap k R) h hi), h, i, hi, rfl⟩

theorem At.eq (ha : At a P) (hb : At b Q) :
    a = b ↔ ∃ u : Rˣ, P = u • Q := by
  obtain ⟨h, i, hi, e⟩ := ha
  obtain ⟨h', j, hj, e'⟩ := hb
  erw [Over.OverMorphism.ext_iff, e, e', WeierstrassCurve.projModelPoint_eq_projModelPoint_iff]
  simp

theorem At.unique (ha : At a P) (hb : At b P) : a = b :=
  (ha.eq hb).mpr ⟨1, (one_smul _ _).symm⟩

theorem At.map (ha : At a P) (f : R →ₐ[k] S) : At (specMap f ≫ a) (f ∘ P) := by
  obtain ⟨h, i, hi, e⟩ := ha
  change ∃ _ _ _, Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a.left = _
  rw [e, W.SpecMap_projModelPoint]
  have w : f.toRingHom.comp (algebraMap k R) = algebraMap k S := RingHom.ext f.commutes
  generalize_proofs hp
  revert hp
  rw [w]
  exact fun h ↦ ⟨h, i, hi.map f, rfl⟩

theorem At.normalize (ha : At a P) {j : Fin 3} (hj : IsUnit (P j)) :
    ∃ Q, At a Q ∧ Q j = 1 := by
  obtain ⟨h, i, hi, e⟩ := ha
  let u := hj.unit⁻¹
  exact ⟨(u : R) • P, ⟨_, i, u.isUnit.mul hi, e.trans
    (WeierstrassCurve.projModelPoint_smul (hP := h) u hi).symm⟩, Units.inv_mul hj.unit⟩

theorem At.charts [IsLocalRing R] (a : SpecOver k R ⟶ model W) :
    (∃ x y, At a ![x, y, 1]) ∨ (∃ x z, At a ![x, 1, z] ∧ ¬ IsUnit z) := by
  obtain ⟨P, h, i, hi, e⟩ := W.exists_eq_projModelPoint (g := algebraMap k R) (x := a.left)
    (Over.w a)
  have ha : At a P := ⟨h, i, hi, e⟩
  by_cases hz : IsUnit (P 2)
  · obtain ⟨Q, hQ, eq⟩ := ha.normalize hz
    exact .inl ⟨Q 0, Q 1, by convert hQ using 1; funext j; fin_cases j <;> simp [eq]⟩
  have hy : IsUnit (P 1) := by
    by_contra ny
    let r := IsLocalRing.residue R
    have z : r (P 2) = 0 := not_ne_iff.mp (mt (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hz)
    have y : r (P 1) = 0 := not_ne_iff.mp (mt (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ny)
    have x := WeierstrassCurve.Projective.X_eq_zero_of_Z_eq_zero (h.map r) z
    apply (hi.map r).ne_zero
    fin_cases i <;> assumption
  obtain ⟨Q, hQ, eq⟩ := ha.normalize hy
  have nz : ¬ IsUnit (Q 2) := by
    obtain ⟨u, rfl⟩ := (ha.eq hQ).mp rfl
    exact fun h ↦ hz (u.isUnit.mul h)
  exact .inr ⟨Q 0, Q 2, by convert hQ using 1; funext j; fin_cases j <;> simp [eq], nz⟩

theorem At.equation (ha : At a P) : (coeff W R).Equation P := ha.choose

variable [W.IsElliptic]

theorem At.one : At (1 : SpecOver k R ⟶ model W) ![0, 1, 0] :=
  ⟨_, 1, isUnit_one, W.SpecMap_projModelZero (algebraMap k R)⟩

theorem At.inv (ha : At a P) {i : Fin 3} (hi : IsUnit ((coeff W R).neg P i)) :
    At a⁻¹ ((coeff W R).neg P) := by
  obtain ⟨h, j, hj, e⟩ := ha
  refine ⟨((coeff W R).equation_neg P).mpr h, i, hi, ?_⟩
  change a.left ≫ W.projModelNeg = _
  erw [e, W.projModelPoint_projModelNeg hj hi]

theorem At.add (ha : At a P) (hb : At b Q) {i : Fin 3}
    (hi : IsUnit ((coeff W R).dblAddXYZ P Q i)) :
    At (a * b) ((coeff W R).dblAddXYZ P Q) := by
  obtain ⟨h, j, hj, e⟩ := ha
  obtain ⟨h', l, hl, e'⟩ := hb
  refine ⟨h.dblAddXYZ h', i, hi, ?_⟩
  rw [Hom.mul_def, Over.comp_left, Over.lift_left, WeierstrassCurve.mul_projModelOver_left]
  refine Eq.trans ?_ (W.lift_projModelPoint_additionMorphism_of_isUnit_dblAddXYZ
    (hP := h) (hQ := h') hj hl hi)
  apply congrArg (· ≫ W.additionMorphism)
  apply Limits.pullback.hom_ext
  · exact (Limits.pullback.lift_fst ..).trans (e.trans (Limits.pullback.lift_fst ..).symm)
  · exact (Limits.pullback.lift_snd ..).trans (e'.trans (Limits.pullback.lift_snd ..).symm)

end Elliptic

end Surfaces.Eff
