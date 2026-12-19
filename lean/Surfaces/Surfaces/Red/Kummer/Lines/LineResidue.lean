/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Lines.Bertini
import TauCeti.RingTheory.Etale.Connected
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-! # Irreducibility over the function field of a line -/

public section
noncomputable section

open Polynomial

namespace Surfaces.Red.Kummer

universe u

variable {k : Type u} [Field k]

theorem line_quotient (d m a : k) :
    ∃ e : (Plane k ⧸ lineIdeal m a) ≃+* k[X],
      e.toRingHom.comp (Ideal.Quotient.mk _) = lineSub d m a := by
  let I := lineIdeal m a
  let q := Ideal.Quotient.mk I
  have zero : I ≤ RingHom.ker (lineSub d m a) := by
    rw [show I = Ideal.span {lineEquation m a} from rfl, Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker]
    change lineSub d m a (px k - MvPolynomial.C m * py k - MvPolynomial.C a) = 0
    simp only [lineSub, map_sub, map_mul, planeMap_x, planeMap_y, planeMap_c, map_add]
    ring
  let f := Ideal.Quotient.lift I (lineSub d m a) fun x h ↦ zero h
  have fq (x : Plane k) : f (q x) = lineSub d m a x := Ideal.Quotient.lift_mk _ _ _
  let g := eval₂RingHom (q.comp MvPolynomial.C) (q (py k) - q (MvPolynomial.C d))
  have gf : g.comp f = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    change (g.comp f).comp q = (RingHom.id _).comp q
    apply plane_ext
    · intro b
      simp [fq, lineSub, g]
    · have hx : q (px k - MvPolynomial.C m * py k - MvPolynomial.C a) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [map_sub, map_sub, map_mul] at hx
      simp only [RingHom.comp_apply, RingHom.id_apply, fq, lineSub, planeMap_x, g,
        coe_eval₂RingHom, eval₂_C, eval₂_X, map_add, map_mul]
      rw [sub_eq_zero.mp (show q (px k) -
        (q (MvPolynomial.C m) * q (py k) + q (MvPolynomial.C a)) = 0 by
          rwa [← sub_sub])]
      ring
    · simp [fq, lineSub, g]
  have fg : f.comp g = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro b
      simp [g, fq, lineSub]
    · simp [g, fq, lineSub]
  exact ⟨RingEquiv.ofRingHom f g fg gf, RingHom.ext fq⟩

theorem line_residue_irr {d m a : k} {p : (Plane k)[X]} (mon : p.Monic)
    (irr : Irreducible (p.map (lineSub d m a))) :
    Irreducible (p.map (algebraMap (Plane k) (lineIdeal m a).ResidueField)) := by
  let I := lineIdeal m a
  obtain ⟨e, he⟩ := line_quotient d m a
  have : IsIntegrallyClosed (Plane k ⧸ I) := IsIntegrallyClosed.of_equiv e.symm
  have hq := monic_irr_of_map e.toRingHom (mon.map (Ideal.Quotient.mk I))
    (by rw [map_map, he]; exact irr)
  have h := ((mon.map (Ideal.Quotient.mk I)).irreducible_iff_irreducible_map_fraction_map
    (K := I.ResidueField)).mp hq
  rw [map_map, show (algebraMap _ I.ResidueField).comp (Ideal.Quotient.mk I) =
    algebraMap (Plane k) I.ResidueField from RingHom.ext I.algebraMap_quotient_residueField_mk] at h
  exact h

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

open scoped TensorProduct

/-- Clear both the scalar denominators of the generic point and the denominator
in the standard étale presentation. -/
lemma fiber_polynomial (P : StandardEtalePresentation R B) (I : Ideal R) [I.IsPrime]
    (b : I.Fiber B) :
    ∃ u : I.Fiber B, IsUnit u ∧ ∃ q : I.ResidueField[X],
      b * u = aeval ((Algebra.TensorProduct.includeRight : B →ₐ[R] I.Fiber B) P.x) q := by
  let j : B →ₐ[R] I.Fiber B := Algebra.TensorProduct.includeRight
  obtain ⟨r, hr, x, hx⟩ := Ideal.Fiber.exists_smul_eq_one_tmul I b
  obtain ⟨q, n, hq⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x x
  have unit : IsUnit (algebraMap R (I.Fiber B) r) := by
    rw [IsScalarTower.algebraMap_apply R I.ResidueField (I.Fiber B)]
    exact (show IsUnit (algebraMap R I.ResidueField r) from
      isUnit_iff_ne_zero.mpr (mt Ideal.algebraMap_residueField_eq_zero.mp hr)).map _
  refine ⟨_, unit.mul ((P.hasMap.2.map j).pow n), q.map (algebraMap R I.ResidueField), ?_⟩
  rw [← mul_assoc, mul_comm b, ← Algebra.smul_def, hx, aeval_map_algebraMap]
  change j x * j _ ^ n = aeval (j P.x) q
  rw [aeval_algHom_apply, ← hq, map_mul, map_pow]

theorem fiber_idempotent (P : StandardEtalePresentation R B) (I : Ideal R) [I.IsPrime]
    [Nontrivial (I.Fiber B)] {p : R[X]} (mon : p.Monic) (root : aeval P.x p = 0)
    (irr : Irreducible (p.map (algebraMap R I.ResidueField)))
    (e : I.Fiber B) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  let j : B →ₐ[R] I.Fiber B := Algebra.TensorProduct.includeRight
  let f := p.map (algebraMap R I.ResidueField)
  have hz : aeval (j P.x) f = 0 := by
    unfold f
    rw [aeval_map_algebraMap, aeval_algHom_apply, root, map_zero]
  obtain ⟨u, hu, g, hg⟩ := fiber_polynomial P I e
  obtain ⟨v, hv, h, hh⟩ := fiber_polynomial P I (1 - e)
  have prod : aeval (j P.x) (g * h) = 0 := by
    rw [map_mul, ← hg, ← hh, mul_mul_mul_comm, mul_sub, mul_one, he.eq, sub_self, zero_mul]
  have dvd : f ∣ g * h := by
    unfold f
    rw [minpoly.eq_of_irreducible_of_monic irr hz (mon.map _)]
    exact minpoly.dvd _ _ prod
  rcases (irreducible_iff_prime.mp irr).dvd_or_dvd dvd with dg | dh
  · left
    apply hu.mul_right_cancel
    rw [hg, zero_mul]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero dg hz
  · right
    apply Eq.symm
    apply sub_eq_zero.mp
    apply hv.mul_right_cancel
    rw [hh, zero_mul]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero dh hz

/-- The derivative of the minimal polynomial cannot vanish at a standard
étale generator, even when the given monic equation is reducible. -/
theorem generator_derivative [IsDomain R] [IsIntegrallyClosed R] [IsDomain B]
    [Module.IsTorsionFree R B] (P : StandardEtalePresentation R B) :
    derivative (minpoly R P.x) ≠ 0 := by
  have int : IsIntegral R P.x := ⟨P.f, P.monic_f, P.hasMap.1⟩
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd int P.hasMap.1
  intro h
  apply P.hasMap.isUnit_derivative_f.ne_zero
  rw [hq, derivative_mul, h, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

/-- A nonzero polynomial in the two line parameters ensures that the generic
point of the line lies in the image of the chart. -/
lemma general_line_nonempty [Infinite k] (S : Type u) [CommRing S] [IsDomain S]
    [Algebra (Plane k) S] [Algebra.IsStandardEtale (Plane k) S] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ ∀ m a : k, (Q.eval (C m)).eval a ≠ 0 →
      Nontrivial ((lineIdeal m a).Fiber S) := by
  obtain ⟨r, nr, hit⟩ := range_contains_open _ (FaithfulSMul.algebraMap_injective (Plane k) S)
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨c, d, hcd⟩ := nonzero_at nr
  let Q := planeMap (C.comp C) (C X + X * C (C d)) (C (C d)) r
  have ev (m a : k) : (Q.eval (C m)).eval a = atPoint (a + m * d) d r := by
    have eq : ((evalRingHom a).comp (evalRingHom (C m))).comp
        (planeMap (C.comp C) (C X + X * C (C d)) (C (C d))) = atPoint (a + m * d) d := by
      apply plane_ext <;> simp [atPoint, -X_mul_C]
    rw [← eq]
    rfl
  have nq : Q ≠ 0 := by
    intro h
    have e := ev 0 c
    simp [h] at e
    exact hcd e.symm
  refine ⟨Q, nq, fun m a ha ↦ ?_⟩
  let P : PrimeSpectrum (Plane k) := ⟨lineIdeal m a, inferInstance⟩
  apply (PrimeSpectrum.nontrivial_iff_mem_rangeComap (S := S) P).mpr
  apply hit
  have le : lineIdeal m a ≤ RingHom.ker (atPoint (a + m * d) d) := by
    rw [lineIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change atPoint (a + m * d) d (px k - MvPolynomial.C m * py k - MvPolynomial.C a) = 0
    simp [atPoint]
  exact fun hr ↦ ha ((ev m a).trans (le hr))

/-- The generic algebra is a domain for every line outside a proper algebraic
subset of the plane of parameters. -/
theorem line_fibers (k : Type u) [Field k] [IsAlgClosed k] : LineFibers k := by
  intro S _ _ _ _
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (Plane k) S) := inferInstance
  have int : IsIntegral (Plane k) P.x := ⟨P.f, P.monic_f, P.hasMap.1⟩
  obtain ⟨d, D, nD, good⟩ := general_irreducible (minpoly.monic int)
    (minpoly.irreducible int) (generator_derivative P)
  obtain ⟨Q, nQ, hit⟩ := general_line_nonempty (k := k) S
  refine ⟨D * Q, mul_ne_zero nD nQ, fun m a h ↦ ?_⟩
  rw [eval_mul, eval_mul] at h
  have := hit m a (right_ne_zero_of_mul h)
  have idem := fiber_idempotent P (lineIdeal m a) (minpoly.monic int) (minpoly.aeval _ _)
    (line_residue_irr (minpoly.monic int) (good m a (left_ne_zero_of_mul h)))
  have := TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr idem
  exact TauCeti.Algebra.Etale.isDomain_of_connectedSpace (lineIdeal m a).ResidueField _

/-- On every integral standard étale plane chart there is a direction in which
the generic algebras of almost all parallel lines have trivial idempotents. -/
theorem parallel_lines (k : Type u) [Field k] [IsAlgClosed k] : ParallelLines k := by
  exact (line_fibers k).parallel

end Surfaces.Red.Kummer
