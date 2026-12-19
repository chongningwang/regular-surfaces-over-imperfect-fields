/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Hensel
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Descending monic factors by Hensel uniqueness -/

public section
noncomputable section

open Polynomial

namespace Surfaces.Red.Kummer

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

abbrev seriesMap (R : Type u) [CommRing R] : R[X] →+* PowerSeries R :=
  coeToPowerSeries.ringHom

lemma series_zero (P : R[X][X]) :
    (P.map (seriesMap R)).map PowerSeries.constantCoeff = P.map constantCoeff := by
  rw [map_map]
  rfl

lemma series_change (j : R →+* S) (P : R[X][X]) :
    (P.map (seriesMap R)).map (PowerSeries.map j) =
      (P.map (mapRingHom j)).map (seriesMap S) := by
  rw [map_map, map_map]
  congr 1
  exact RingHom.ext fun p ↦ polynomial_map_coe.symm

lemma series_descent (j : R →+* S) (G : (PowerSeries R)[X]) (g : S[X][X])
    (h : G.map (PowerSeries.map j) = g.map (seriesMap S)) :
    ∃ a : R[X][X], a.map (mapRingHom j) = g := by
  apply (mem_lifts g).mp
  apply (lifts_iff_coeff_lifts g).mpr
  intro n
  apply (mem_lifts (f := j) _).mp
  apply (lifts_iff_coeff_lifts _).mpr
  intro i
  refine ⟨PowerSeries.coeff i (G.coeff n), ?_⟩
  have eq := congrArg (fun p : (PowerSeries S)[X] ↦ PowerSeries.coeff i (p.coeff n)) h
  simpa only [coeff_map, PowerSeries.coeff_map, seriesMap, coeToPowerSeries.ringHom_apply,
    coeff_coe] using eq

theorem descend_factor (j : R →+* S) {P : R[X][X]} (mon : P.Monic)
    {g h : S[X][X]} (mg : g.Monic) (eq : g * h = P.map (mapRingHom j))
    {a b : R[X]} (ma : a.Monic) (cop : IsCoprime a b) (ab : P.map constantCoeff = a * b)
    (ga : g.map constantCoeff = a.map j) :
    ∃ A B : R[X][X], A.map (mapRingHom j) = g ∧ B.map (mapRingHom j) = h := by
  obtain ⟨G, H, mG, _, cG, cH, prod⟩ :=
    (mon.map (seriesMap R)).exists_monic_mul_eq_of_isCoprime ma cop
      ((series_zero P).trans ab)
  have sc (F : (PowerSeries R)[X]) :
      (F.map (PowerSeries.map j)).map PowerSeries.constantCoeff =
        (F.map PowerSeries.constantCoeff).map j := by
    rw [map_map, map_map]
    congr 1
  obtain ⟨u, v⟩ := (mG.map (PowerSeries.map j)).eq_and_eq_of_mul_eq_mul_of_isCoprime
    (H := H.map (PowerSeries.map j)) (H' := h.map (seriesMap S))
    (mg.map (seriesMap S)) (by rw [sc, cG, series_zero, ga])
    (by rw [sc, sc, cG, cH]; exact cop.map (mapRingHom j))
    (by rw [← Polynomial.map_mul, prod, series_change, ← eq, Polynomial.map_mul])
  obtain ⟨A, ha⟩ := series_descent j _ _ u
  obtain ⟨B, hb⟩ := series_descent j _ _ v
  exact ⟨A, B, ha, hb⟩

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

lemma constant_factor [IsAlgClosed k] {f : k[X]} (hf : f.Monic)
    {g : L[X]} (hg : g.Monic) (hd : g ∣ f.map (algebraMap k L)) :
    ∃ a : k[X], a.map (algebraMap k L) = g := by
  have h := integralClosure.mem_lifts_of_monic_of_dvd_map L hf hg hd
  apply (mem_lifts _).mp
  apply (lifts_iff_coeff_lifts _).mpr
  intro n
  obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).mp h n
  obtain ⟨c, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2 x
  exact ⟨c, hx⟩

lemma map_at_zero (j : R →+* S) (P : R[X][X]) :
    (P.map (mapRingHom j)).map constantCoeff = (P.map constantCoeff).map j := by
  rw [map_map, map_map]
  congr 1
  exact RingHom.ext fun p ↦ coeff_map (p := p) j 0

/-- Irreducibility survives an extension of coefficients if the section at
the origin is a separable polynomial defined over algebraically closed constants. -/
theorem irreducible_lift [IsDomain R] [Algebra k R] [IsAlgClosed k]
    (j : R →ₐ[k] L) (inj : Function.Injective j) {P : R[X][X]}
    (mon : P.Monic) (irr : Irreducible P) {f : k[X]} (sep : f.Separable)
    (at0 : P.map constantCoeff = f.map (algebraMap k R)) :
    Irreducible (P.map (mapRingHom j.toRingHom)) := by
  let J := mapRingHom j.toRingHom
  have hi : Function.Injective J := Polynomial.map_injective _ inj
  have mf : f.Monic :=
    (algebraMap k R).injective.monic_map_iff.mpr (at0 ▸ mon.map constantCoeff)
  have comm (q : k[X]) :
      (q.map (algebraMap k R)).map j.toRingHom = q.map (algebraMap k L) := by
    rw [map_map, show j.toRingHom.comp (algebraMap k R) = algebraMap k L from
      RingHom.ext j.commutes]
  refine (mon.map J).irreducible_iff_natDegree.mpr ⟨fun he ↦ irr.ne_one
    (Polynomial.map_injective J hi (he.trans (Polynomial.map_one J).symm)), ?_⟩
  intro g h mg mh he
  have fac : g.map constantCoeff * h.map constantCoeff = f.map (algebraMap k L) := by
    rw [← Polynomial.map_mul, he, map_at_zero, at0, comm]
  obtain ⟨a, ha⟩ := constant_factor mf (mg.map _) (dvd_of_mul_right_eq _ fac)
  obtain ⟨b, hb⟩ := constant_factor mf (mh.map _) (dvd_of_mul_left_eq _ fac)
  have ab : a * b = f := Polynomial.map_injective _ (algebraMap k L).injective
    (by rw [Polynomial.map_mul, ha, hb, fac])
  have ma := (algebraMap k L).injective.monic_map_iff.mpr (ha.symm ▸ mg.map constantCoeff)
  have cop : IsCoprime a b := Separable.isCoprime (ab.symm ▸ sep)
  obtain ⟨A, B, rfl, rfl⟩ := descend_factor j.toRingHom mon mg he
    (ma.map (algebraMap k R)) (cop.map (mapRingHom (algebraMap k R)))
    (by rw [at0, ← ab, Polynomial.map_mul]; rfl) (by rw [comm, ha])
  rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi]
  exact (mon.irreducible_iff_natDegree.mp irr).2 _ _ (hi.monic_map_iff.mpr mg)
    (hi.monic_map_iff.mpr mh) (Polynomial.map_injective J hi
      (by rw [Polynomial.map_mul]; exact he))

end Surfaces.Red.Kummer
