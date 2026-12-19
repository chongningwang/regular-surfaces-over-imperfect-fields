/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FlatResidue

/-! # Saturation of a pair of independent sections

After dividing a putative cancellation by the coefficient of largest
pole order, one obtains a residue proportionality on that fiber.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {ι : Type*} [Fintype ι]

@[expose] noncomputable def genericSum {X B : Scheme.{u}} [IsIntegral X] [IsIntegral B]
    (g : X ⟶ B) [IsDominant g] (x : ι → X.functionField) (c : ι → B.functionField) :
    X.functionField := ∑ t, g.functionFieldMap.hom (c t) * x t

theorem card_other (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ι) :
    Fintype.card {s // s ≠ t} = Fintype.card ι - 1 := by
  simp

namespace FlatRuling

variable {A : Model k} {r : NegativeRuling k A.X A.K} {D : SchemeWeilDivisor A.X}
  (a : FlatRuling A r) (eff : ∀ i, 0 ≤ D i) (orth : A.regular.pairing D A.K = 0)
  {i : CodimensionOnePoint A.X} {j : CodimensionOnePoint r.B} (ij : r.g i = j)
  {x : ι → A.X.functionField} (sec : ∀ t, InSystem D (x t)) (lin : LinearIndependent k x)

include a eff orth ij sec lin

omit [Fintype ι] in
theorem pair_pole {t s : ι} (ne : t ≠ s) {u v : r.B.functionField}
    (lt : r.B.ord u (j : r.B) < 0) (le : r.B.ord u (j : r.B) ≤ r.B.ord v (j : r.B))
    (reg : OrderGe i 0 (r.g.functionFieldMap.hom u * x t +
      r.g.functionFieldMap.hom v * x s)) : False := by
  have nu : u ≠ 0 := fun h ↦ by simp [h, Scheme.ord_zero] at lt
  have nz := (map_ne_zero_iff _ r.g.functionFieldMap.hom.injective).mpr nu
  have ny := lin.ne_zero s
  have cl : IsClosed {r.g (i : A.X)} := ij.symm ▸ codim_closed k j
  have rv : OrderGe j 0 (-(v / u)) := by
    apply OrderGe.neg
    by_cases h : v = 0
    · rw [h, zero_div]
      exact OrderGe.zero j 0
    exact OrderGe.of_le (by rw [Scheme.ord_div _ h nu]; exact sub_nonneg.mpr le)
  have eq : OrderGe i 1 (x t / x s - r.g.functionFieldMap.hom (-(v / u))) := by
    have h : (x t / x s - r.g.functionFieldMap.hom (-(v / u))) *
        (r.g.functionFieldMap.hom u * x s) =
        r.g.functionFieldMap.hom u * x t + r.g.functionFieldMap.hom v * x s := by
      rw [map_neg, map_div₀]
      field_simp
      ring
    rw [← h] at reg
    apply (reg.cancel_mul (mul_ne_zero nz ny)).mono
    rw [Scheme.ord_mul nz ny, a.order_zero eff orth (sec s) cl, a.minimal.order_eq A.serre ij]
    omega
  obtain ⟨c, hc⟩ := a.proportional orth (sec t) (sec s) ny ij rv eq
  exact ne (lin.eq_of_smul_apply_eq_smul_apply 1 c t s one_ne_zero (by rw [one_smul, hc]))

theorem small_saturation (small : Fintype.card ι ≤ 2) {c : ι → r.B.functionField}
    (reg : OrderGe i 0 (genericSum r.g x c)) (l : ι) :
    0 ≤ r.B.ord (c l) (j : r.B) := by
  classical
  by_contra! low
  obtain ⟨t, _, min⟩ := Finset.univ.exists_min_image (fun t ↦ r.B.ord (c t) (j : r.B))
    ⟨l, Finset.mem_univ _⟩
  have neg := (min l (Finset.mem_univ l)).trans_lt low
  by_cases other : ∃ s : ι, s ≠ t
  · obtain ⟨s, ne⟩ := other
    have one : Fintype.card {v // v ≠ t} ≤ 1 := by rw [card_other]; omega
    have e : genericSum r.g x c = r.g.functionFieldMap.hom (c t) * x t +
        r.g.functionFieldMap.hom (c s) * x s := by
      rw [genericSum, Fintype.sum_eq_add_sum_subtype_ne _ t,
        Fintype.sum_eq_single (⟨s, ne⟩ : {v // v ≠ t}) (fun v h ↦
          (h (Fintype.card_le_one_iff.mp one v _)).elim)]
    rw [e] at reg
    exact a.pair_pole eff orth ij sec lin (Ne.symm ne) neg (min s (Finset.mem_univ _)) reg
  rw [genericSum, Fintype.sum_eq_single t (fun v h ↦ (other ⟨v, h⟩).elim)] at reg
  have cl : IsClosed {r.g (i : A.X)} := ij.symm ▸ codim_closed k j
  have nz : c t ≠ 0 := fun h ↦ by simp [h, Scheme.ord_zero] at neg
  have n := (map_ne_zero_iff _ r.g.functionFieldMap.hom.injective).mpr nz
  have h := reg.nonneg
  rw [Scheme.ord_mul n (lin.ne_zero t), a.order_zero eff orth (sec t) cl,
    a.minimal.order_eq A.serre ij] at h
  omega

end FlatRuling

end Surfaces.Eff
