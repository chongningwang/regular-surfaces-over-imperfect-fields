/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.Representation

/-! # Fourth derivatives and scalar multiplication on the torus -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

def fourth : torusRing →+ B where
  toFun x := ⟨⟨delta (delta (delta (delta x.val))), delta_five _⟩,
    delta_mem (delta_mem (delta_mem (delta_mem x.property)))⟩
  map_zero' := by apply Subtype.ext; apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; apply Subtype.ext; simp

abbrev raw (x : B) : K := x.val.val
abbrev up (x : B) : torusRing := ⟨raw x, x.property⟩

theorem fourth_mul (x : torusRing) (b : B) :
    fourth (x * up b) = fourth x * b := by
  apply Subtype.ext
  apply Subtype.ext
  have e (a : K) : delta (a * raw b) = delta a * raw b := by
    rw [Derivation.leibniz, show delta (raw b) = 0 from b.val.property,
      smul_zero, zero_add, smul_eq_mul, mul_comm]
  change delta (delta (delta (delta (x.val * raw b)))) = _
  rw [e, e, e, e]
  rfl

theorem fourth_scalar (c : ell) (a : k) (v : Lattice) :
    fourth (Tm (c • a) v) = algebraMap ell B c * fourth (Tm a v) := by
  rw [mul_comm, ← fourth_mul]
  congr 1
  apply Subtype.ext
  change term (c • a) v = term a v * includeK (c : k)
  change includeK ((c : k) * a) * _ = _
  rw [map_mul]
  ring

theorem fourth_onto : Function.Surjective fourth := by
  let z : torusRing := ⟨c₁^4, torusRing.pow_mem (c_mem 0) _⟩
  have e : fourth (-z) = 1 := by
    rw [map_neg]
    apply Subtype.ext
    apply Subtype.ext
    change -delta (delta (delta (delta (c₁^4)))) = 1
    simp only [Derivation.leibniz_pow, delta_c₁, smul_eq_mul, mul_one, map_nsmul]
    norm_num [nsmul_eq_mul]
    have h : (5 : K) = 0 := CharP.cast_eq_zero K 5
    linear_combination -5 * h
  intro y
  exact ⟨-z * up y, by rw [fourth_mul, e, one_mul]⟩

theorem fourth_side (i : Fin 4) (a : k) (v : Lattice) (h : 4 * loss i ≤ wt i v) :
    raw (fourth (Tm a v)) ∈ sideRing i :=
  derivative_side i 4 a v (by simpa using h)

theorem bounded_mul (F : torusRing →+ ell) (i : Fin 4) (h : Bounded F i)
    (x : torusRing) : Bounded (F.comp (AddMonoidHom.mulRight x)) i := by
  have aux : ∃ hx : x.val ∈ torusRing,
      Bounded (F.comp (AddMonoidHom.mulRight (⟨x.val, hx⟩ : torusRing))) i := by
    refine torus_induction (P := fun z ↦ ∃ hz : z ∈ torusRing,
      Bounded (F.comp (AddMonoidHom.mulRight (⟨z, hz⟩ : torusRing))) i) ?_ ?_ x.property
    · intro b w
      obtain ⟨d, hd⟩ := h
      refine ⟨term_mem b w, d - wt i w, fun a v hv ↦ ?_⟩
      have e : Tm a v * Tm b w = Tm (a * b) (v + w) := by
        apply Subtype.ext
        exact (mul_mul_mul_comm _ _ _ _).trans (by rw [Tm]; simp [term, monomial_mul])
      change F (Tm a v * Tm b w) = 0
      rw [e]
      apply hd
      simp only [wt, value, Prod.fst_add, Prod.snd_add, mul_add] at *
      linarith
    · rintro z w ⟨hz, d, hd⟩ ⟨hw, e, he⟩
      refine ⟨torusRing.add_mem hz hw, max d e, fun a v hv ↦ ?_⟩
      change F (Tm a v * (⟨z, hz⟩ + ⟨w, hw⟩ : torusRing)) = 0
      rw [mul_add, map_add]
      exact (congrArg₂ (· + ·) (hd a v (max_le_iff.mp hv).1)
        (he a v (max_le_iff.mp hv).2)).trans (add_zero _)
  exact aux.choose_spec

theorem res_scalar (c : ell) (x : K) : res (includeK (c : k) * x) = c * res x := by
  change top (coeff ((c : k) • x)) = _
  rw [LinearMap.map_smul]
  exact top.map_smul c _

end
end Surfaces.Eff.OrderFive.Residue
