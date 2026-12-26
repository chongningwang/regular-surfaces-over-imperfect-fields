/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PrincipalTree
public import Mathlib.RingTheory.Polynomial.Basic

/-! # The exceptional fibre on a parameter chart is an affine line -/

public section

open IsLocalRing Polynomial TauCeti.IsLocalRing TauCeti.IsRegularLocalRing

namespace Surfaces.Eff.QuadraticTransform

variable {R : Type*} [CommRing R]

private theorem regular_mod [IsDomain R] {u v : R} (hu : Prime u) (hv : ¬ u ∣ v) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span {v}) u) := by
  let q := Ideal.Quotient.mk (Ideal.span {v})
  intro a b h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  change q u * q a = q u * q b at h
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub, Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨r, rfl⟩ := (hu.dvd_or_dvd (show u ∣ v * c from ⟨a - b, hc.symm⟩)).resolve_left hv
  apply Ideal.Quotient.eq.mpr
  exact Ideal.mem_span_singleton.mpr ⟨r, mul_left_cancel₀ hu.ne_zero (by rw [hc]; ring)⟩

variable [IsRegularLocalRing R] {x y : R}

private theorem projection (dim : ringKrullDim R = 2) (gen : maximalIdeal R = Ideal.span {x,y})
    (t : Chart x) (rel : algebraMap R (Chart x) x * t = algebraMap R (Chart x) y) :
    ∃ f : Chart x →+* (ResidueField R)[X],
      (∀ a, f (algebraMap R (Chart x) a) = C (residue R a)) ∧ f t = X := by
  have hp := not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (R := R) (dim ▸ by decide)
  have hx := mem_maximalIdeal_of_span_pair_eq_maximalIdeal gen.symm
  have hy : y ∈ maximalIdeal R := gen.symm ▸ Ideal.subset_span (by simp)
  have px := (Ideal.span_singleton_prime (ne_zero_of_span_pair_eq_maximalIdeal hp gen.symm)).mp
    (span_singleton_isPrime_of_notMem_sq hx (notMem_sq_of_span_pair_eq_maximalIdeal hp gen.symm))
  have nd := notMem_span_singleton_of_span_pair_eq_maximalIdeal hp gen.symm
  let P := C x * X - C y
  let J := Ideal.span {P}
  let D := R[X] ⧸ J
  let q := Ideal.Quotient.mk J
  have reg : IsLeftRegular (algebraMap R D x) := by
    change IsLeftRegular (q (C x))
    apply regular_mod (prime_C_iff.mpr px)
    intro dv
    have a := map_dvd (evalRingHom 0) dv
    apply nd
    exact Ideal.mem_span_singleton.mpr (by simpa [P] using a)
  have eq : algebraMap R D x * q X = algebraMap R D y := by
    change q (C x) * q X = q (C y)
    rw [← map_mul, Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_singleton P)
  have le : (maximalIdeal R).map (algebraMap R D) ≤ Ideal.span {algebraMap R D x} := by
    rw [gen, Ideal.map_span, Set.image_pair, Ideal.span_le]
    exact Set.insert_subset (Ideal.subset_span (by simp))
      (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr ⟨_, eq.symm⟩))
  let g := Ideal.affineBlowupLift (maximalIdeal R) x (Localization.Away x) le reg
  have gt : g t = q X := by
    apply reg
    dsimp only
    rw [eq, ← g.commutes, ← g.commutes, ← map_mul, rel]
  let e := Polynomial.mapRingHom (residue R)
  have hz : J ≤ RingHom.ker e := by
    rw [show J = _ from rfl, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [e, P, (residue_eq_zero_iff x).mpr hx, (residue_eq_zero_iff y).mpr hy]
  let l := Ideal.Quotient.lift J e (fun _ h ↦ hz h)
  refine ⟨l.comp g.toRingHom, fun a ↦ ?_, ?_⟩
  · change l (g (algebraMap R (Chart x) a)) = _
    rw [g.commutes]
    change e (C a) = _
    simp [e]
  change l (g t) = _
  rw [gt]
  change e X = _
  simp [e]

private theorem line_of_projection {B : Type*} [CommRing B] [Algebra R B]
    (t : B) (mono : Algebra.adjoin R {t} = ⊤)
    (f : B →+* (ResidueField R)[X]) (fc : ∀ a, f (algebraMap R B a) = C (residue R a))
    (ft : f t = X) (J : Ideal B) (eJ : J = (maximalIdeal R).map (algebraMap R B)) :
    Nonempty ((B ⧸ J) ≃+* (ResidueField R)[X]) := by
  let q := Ideal.Quotient.mk J
  let e : ResidueField R →+* B ⧸ J := Ideal.Quotient.lift (maximalIdeal R) (q.comp (algebraMap R B))
    (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (eJ.symm ▸ Ideal.mem_map_of_mem _ ha))
  let g : (ResidueField R)[X] →+* B ⧸ J := eval₂RingHom e (q t)
  have le : J ≤ RingHom.ker f := by
    rw [eJ, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, fc, (residue_eq_zero_iff a).mpr ha, map_zero]
  let l := Ideal.Quotient.lift J f (fun _ h ↦ le h)
  have inv : l.comp g = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      obtain ⟨b, rfl⟩ := residue_surjective a
      change l (eval₂ e (q t) _) = _
      rw [eval₂_C]
      exact fc b
    · change l (eval₂ e (q t) _) = _
      rw [eval₂_X]
      exact ft
  have sur : Function.Surjective g := by
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hb : b ∈ Algebra.adjoin R {t} := mono.symm ▸ Algebra.mem_top
    change q b ∈ g.range
    induction hb using Algebra.adjoin_induction with
    | mem z hz =>
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact ⟨X, by simp [g]⟩
    | algebraMap a =>
      refine ⟨C (residue R a), ?_⟩
      change eval₂ e (q t) _ = _
      rw [eval₂_C]
      rfl
    | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
    | mul _ _ _ _ h k => rw [map_mul]; exact mul_mem h k
  have left : Function.LeftInverse l g := fun a ↦ DFunLike.congr_fun inv a
  exact ⟨(RingEquiv.ofBijective g ⟨left.injective, sur⟩).symm⟩

/-- The closed fibre in either standard chart is an affine line over
the residue field, with no separability assumption. -/
theorem exceptional_line (dim : ringKrullDim R = 2) (gen : maximalIdeal R = Ideal.span {x,y}) :
    Nonempty ((Chart x ⧸ Ideal.span {algebraMap R (Chart x) x}) ≃+* (ResidueField R)[X]) := by
  obtain ⟨t, rel, mono⟩ := chart_generator gen
  obtain ⟨f, fc, ft⟩ := projection dim gen t rel
  apply line_of_projection t mono f fc ft
  have hx := mem_maximalIdeal_of_span_pair_eq_maximalIdeal gen.symm
  exact (Ideal.map_algebraMap_affineBlowup (S := Localization.Away x) hx).symm

end Surfaces.Eff.QuadraticTransform
