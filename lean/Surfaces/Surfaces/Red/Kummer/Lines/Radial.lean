/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Lines.FactorLift
public import Surfaces.Red.Kummer.Lines.SpreadFactors
public import Surfaces.Red.Kummer.Pencils.LineComponents

import Mathlib.Algebra.MvPolynomial.Funext

/-! # The polynomial of a line through a fixed center -/

public section
noncomputable section

open Polynomial

namespace Surfaces.Red.Kummer

universe u

variable {k : Type u} [Field k]

abbrev px (k : Type u) [Field k] : Plane k := MvPolynomial.X 0
abbrev py (k : Type u) [Field k] : Plane k := MvPolynomial.X 1

@[expose] def planeMap {A : Type u} [CommRing A] (f : k →+* A) (x y : A) : Plane k →+* A :=
  MvPolynomial.eval₂Hom f ![x, y]

variable {A : Type u} [CommRing A]

@[simp] lemma planeMap_x (f : k →+* A) (x y : A) : planeMap f x y (px k) = x := by
  simp [planeMap, px]

@[simp] lemma planeMap_y (f : k →+* A) (x y : A) : planeMap f x y (py k) = y := by
  simp [planeMap, py]

@[simp] lemma planeMap_c (f : k →+* A) (x y : A) (c : k) :
    planeMap f x y (MvPolynomial.C c) = f c := MvPolynomial.eval₂Hom_C _ _ _

lemma plane_ext {f g : Plane k →+* A}
    (hc : ∀ c : k, f (MvPolynomial.C c) = g (MvPolynomial.C c))
    (hx : f (px k) = g (px k)) (hy : f (py k) = g (py k)) : f = g := by
  apply MvPolynomial.ringHom_ext hc
  intro i
  fin_cases i
  · exact hx
  · exact hy

/-- Parameterize the line by y minus the second coordinate of the center. -/
@[expose] def radial (c d : k) : Plane k →+* k[X][X] :=
  planeMap (C.comp C) (C (C c) + C X * X) (C (C d) + X)

@[expose] def atPoint (c d : k) : Plane k →+* k := planeMap (RingHom.id k) c d

lemma radial_zero (c d : k) :
    constantCoeff.comp (radial c d) = C.comp (atPoint c d) := by
  apply plane_ext <;> simp [radial, atPoint]

lemma py_sub_ne (d : k) : py k - MvPolynomial.C d ≠ 0 := by
  intro h
  have e := congrArg (atPoint 0 (d + 1)) h
  simp [atPoint] at e

/-- Recover both plane coordinates by evaluating the slope as a rational function. -/
lemma radial_inverse (c d : k) : ∃ j : k[X][X] →+* FractionRing (Plane k),
    j.comp (radial c d) = algebraMap (Plane k) (FractionRing (Plane k)) := by
  let F := FractionRing (Plane k)
  let φ := algebraMap (Plane k) F
  let r := φ (py k - MvPolynomial.C d)
  let s := φ (px k - MvPolynomial.C c) / r
  have hr : r ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr (py_sub_ne d)
  refine ⟨eval₂RingHom (eval₂RingHom (φ.comp MvPolynomial.C) s) r, ?_⟩
  apply plane_ext
  · intro a
    simp [radial, φ, F]
  · simp only [radial, RingHom.comp_apply, planeMap_x, coe_eval₂RingHom, eval₂_add,
      eval₂_C, eval₂_mul, eval₂_X, s, div_mul_cancel₀ _ hr, map_sub]
    exact add_sub_cancel _ _
  · simp [radial, r, φ, F]

lemma monic_irr_of_map {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    (f : R →+* S) {p : R[X]} (m : p.Monic) (irr : Irreducible (p.map f)) :
    Irreducible p := by
  refine m.irreducible_iff_natDegree.mpr ⟨fun e ↦ irr.ne_one (by rw [e, Polynomial.map_one]),
    fun g h mg mh he ↦ ?_⟩
  have := ((m.map f).irreducible_iff_natDegree.mp irr).2 _ _ (mg.map f) (mh.map f)
    (by rw [← Polynomial.map_mul, he])
  rwa [mg.natDegree_map, mh.natDegree_map] at this

theorem radial_irr {p : (Plane k)[X]} (m : p.Monic) (irr : Irreducible p) (c d : k) :
    Irreducible (p.map (radial c d)) := by
  obtain ⟨j, eq⟩ := radial_inverse c d
  apply monic_irr_of_map j (m.map _)
  rw [map_map, eq]
  exact m.irreducible_iff_irreducible_map_fraction_map.mp irr

/-- The family over slope and intercept. Its parameter along the line is y - d. -/
@[expose] def movingLine (d : k) : Plane k →+* (Plane k)[X] :=
  planeMap (C.comp MvPolynomial.C) (C (py k) + C (px k) * X) (C (MvPolynomial.C d) + X)

@[expose] def throughPoint (c : k) : Plane k →+* k[X] := planeMap C X (C c)

lemma moving_generic (c d : k) :
    (mapRingHom (throughPoint c)).comp (movingLine d) = radial c d := by
  apply plane_ext <;> simp [movingLine, radial, throughPoint, mapRingHom]

lemma slope_injection {L : Type u} [Field L] (c : k) (f : Plane k →+* L)
    (ker : RingHom.ker f = RingHom.ker (throughPoint c)) :
    let _ := (f.comp MvPolynomial.C).toAlgebra
    ∃ j : k[X] →ₐ[k] L, Function.Injective j ∧ j.toRingHom.comp (throughPoint c) = f := by
  intro alg
  let j := aeval (f (px k)) (R := k)
  have fc : f (py k) = f (MvPolynomial.C c) := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker, RingHom.mem_ker]
    simp [throughPoint]
  have eq : j.toRingHom.comp (throughPoint c) = f := by
    apply plane_ext
    · intro a
      simp [throughPoint, j]
      rfl
    · simp [throughPoint, j]
    · simp [throughPoint, j, fc]
      rfl
  refine ⟨j, ?_, eq⟩
  have sur : Function.Surjective (throughPoint c) := by
    intro p
    refine ⟨aeval (px k) p, ?_⟩
    let u : Plane k →ₐ[k] k[X] :=
      { throughPoint c with commutes' := fun a ↦ planeMap_c C X (C c) a }
    change u _ = _
    rw [← aeval_algHom_apply, show u (px k) = X from planeMap_x _ _ _, aeval_X_left]
    rfl
  change Function.Injective j.toRingHom
  rw [RingHom.injective_iff_ker_eq_bot]
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := sur x
  have hy : y ∈ RingHom.ker (j.toRingHom.comp (throughPoint c)) := hx
  rw [eq, ker] at hy
  exact hy

lemma nonzero_at [Infinite k] {D : Plane k} (hd : D ≠ 0) :
    ∃ a b, atPoint a b D ≠ 0 := by
  by_contra! h
  apply hd
  apply MvPolynomial.funext
  intro x
  have eq : MvPolynomial.eval x = atPoint (x 0) (x 1) := by
    apply plane_ext <;> simp [atPoint, px, py, planeMap]
  rw [eq, h, map_zero]

theorem dense_radial [IsAlgClosed k] {p : (Plane k)[X]} (mon : p.Monic)
    (irr : Irreducible p) (d : k) (E : k[X]) (ne : E ≠ 0)
    (good : ∀ c : k, E.eval c ≠ 0 → (p.map (atPoint c d)).Separable) :
    DenseIrreducible (p.map (movingLine d)) := by
  intro D hd
  let w := aeval (py k) E
  have ev (a b : k) : atPoint a b w = E.eval b := by
    let u : Plane k →ₐ[k] k :=
      { atPoint a b with commutes' := fun t ↦ planeMap_c (RingHom.id k) a b t }
    change u (aeval (py k) E) = _
    rw [← aeval_algHom_apply, show u (py k) = b from planeMap_y _ _ _, coe_aeval_eq_eval]
  have nw : w ≠ 0 := by
    obtain ⟨c, hc⟩ := (finite_setOfPred_isRoot ne).exists_notMem
    exact fun h ↦ hc (show E.eval c = 0 by rw [← ev 0, h, map_zero])
  obtain ⟨a, c, h⟩ := nonzero_at (mul_ne_zero hd nw)
  rw [map_mul, ev] at h
  have nd : throughPoint c D ≠ 0 := by
    intro he
    have eq : (evalRingHom a).comp (throughPoint c) = atPoint a c := by
      apply plane_ext <;> simp [throughPoint, atPoint]
    apply (left_ne_zero_of_mul h)
    rw [← eq, RingHom.comp_apply, he, map_zero]
  refine ⟨⟨RingHom.ker (throughPoint c), RingHom.ker_isPrime _⟩, nd, fun L _ f hf ↦ ?_⟩
  let := (f.comp MvPolynomial.C).toAlgebra
  obtain ⟨j, inj, rfl'⟩ := slope_injection c f hf
  rw [← rfl', ← mapRingHom_comp, map_map, RingHom.comp_assoc, moving_generic, ← map_map]
  apply irreducible_lift j inj (mon.map _) (radial_irr mon irr c d)
    (good c (right_ne_zero_of_mul h))
  rw [map_map, radial_zero, map_map]
  rfl

end Surfaces.Red.Kummer
