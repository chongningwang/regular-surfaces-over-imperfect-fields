/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.Weight

/-! # The local weights of a top form are units upstairs -/

open Red61 Red61.Fields Red61.Charts Red61.Contraction Red61.AffineGluing
open Red61.LocalCoordinates Eff SurfaceLib.LineBundle
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.OrderFive.Weight

noncomputable section
set_option backward.isDefEq.respectTransparency false


private local instance : CommRing S.functionField :=
  (inferInstance : Field S.functionField).toCommRing
private local instance : CommRing Y.functionField :=
  (inferInstance : Field Y.functionField).toCommRing
private local instance : Algebra ell S.functionField := functionFieldAlgebra ell sToBase
private local instance : Algebra ell Y.functionField := functionFieldAlgebra ell yToBase

open Residue

def sf (x : S) : S.presheaf.stalk x →+* L :=
  sFunctionFieldEquiv.toRingEquiv.toRingHom.comp (algebraMap _ S.functionField)

def yf (y : Y) : Y.presheaf.stalk y →+* L :=
  M.subtype.comp (yFunctionFieldEquiv.toRingEquiv.toRingHom.comp (algebraMap _ Y.functionField))

theorem pull (x : S) (r : Y.presheaf.stalk (rho x)) : sf x (rho.stalkMap x r) = yf _ r := by
  have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (genericFieldMap_stalk rho generic x)) r
  exact (congrArg sFunctionFieldEquiv e.symm).trans (field_map _)

theorem descend (x : S) (r : S.presheaf.stalk x) (h : sf x r ∈ M) :
    ∃ a, yf (rho x) a = sf x r := by
  obtain ⟨u, hu⟩ := regular x r
  refine ⟨u, ?_⟩
  change (yFunctionFieldEquiv (algebraMap _ Y.functionField u) : L) = _
  rw [hu, project_spec]
  change sf x r - invariantEuler (invariantEuler (invariantEuler (invariantEuler (sf x r)))) = _
  change invariantEuler (sf x r) = 0 at h
  simp only [h, map_zero, sub_zero]

theorem above (i : Fin 4) (q : PrimeSpectrum (yAtlas.ring i)) :
    ∃ p : PrimeSpectrum (R i), PrimeSpectrum.comap (inclusion i).hom p = q := by
  let := (inclusion i).hom.toAlgebra
  have : Algebra.IsIntegral (yAtlas.ring i) (R i) := by
    apply (Algebra.isIntegral_iff _ _).mpr
    intro a
    let b : yAtlas.ring i := ⟨⟨(a : L)^5, fifth_power_in_M _⟩, (R i).pow_mem a.property 5⟩
    exact IsIntegral.of_pow (n := 5) (by decide) (isIntegral_algebraMap (A := R i) (x := b))
  obtain ⟨p, _, hp, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q.asIdeal
    (⊥ : Ideal (R i)) (by
      intro z hz
      change (inclusion i).hom z = 0 at hz
      have : z = 0 := Subtype.ext (Subtype.ext (congrArg (fun a : R i ↦ (a : L)) hz))
      rw [this]
      exact q.asIdeal.zero_mem)
  exact ⟨⟨p, hp⟩, PrimeSpectrum.ext e⟩

theorem point_eq (i : Fin 4) (p : PrimeSpectrum (R i)) :
    rho (quotientAtlas.chartInclusion i p) =
      yAtlas.chartInclusion i (PrimeSpectrum.comap (inclusion i).hom p) :=
  congrArg (fun f : quotientAtlas.chart i ⟶ Y ↦ f p) (square i)

theorem lift_local {i : Fin 4} (U : YOpen i) (x : S) (q : PrimeSpectrum (yAtlas.ring i))
    (hd : U.d ∉ q.asIdeal) (hx : rho x = yAtlas.chartInclusion i q)
    (a : L) (ha : a ∈ U.A) : a ∈ (sf x).range := by
  obtain ⟨p, rfl⟩ := above i q
  have ex := rho_homeomorph.injective (hx.trans (point_eq i p).symm)
  have : IsFractionRing (quotientAtlas.ring (0 : Fin 4)) L := invariantChart_isFractionRing 0
  have := atlas_chart_isFractionRing quotientAtlas (0 : Fin 4) i
  let j := quotientAtlas.chartToStalkAt i p x ex
  have e (b : R i) : sf x (j b) = b :=
    quotientAtlas.chartToStalkAt_embedding i p x ex _ (s_chart_field_identification i) b
  let := j.toAlgebra
  have := quotientAtlas.chartToStalkAt_isLocalization i p x ex
  let d : R i := (inclusion i).hom U.d
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp
    (IsLocalization.map_units (S.presheaf.stalk x) (⟨d, hd⟩ : p.asIdeal.primeCompl))
  obtain ⟨n, hn⟩ := U.clear a ha
  let b : R i := ⟨_, hn⟩
  have eq : j d * u = 1 := hu
  refine ⟨j b * u^n, ?_⟩
  rw [map_mul, e]
  change a * (d : L)^n * _ = _
  rw [← e d, mul_assoc, ← map_pow, ← map_mul, ← mul_pow, eq, one_pow, map_one, mul_one]

abbrev stalk (y : Y) := (modulePresheafAbPresheaf Y yTop.val).stalk y
local instance (y : Y) : Module (Y.presheaf.stalk y) (stalk y) :=
  schemeModuleStalkModule Y yTop.val y

def val (y : Y) (m : stalk y) : L := (yFunctionFieldEquiv (yTopLine.ev y m) : L) / scale

theorem val_smul (y : Y) (a : Y.presheaf.stalk y) (m : stalk y) :
    val y (a • m) = yf y a * val y m := by
  rw [val, yTopLine.ev_smul, map_mul, Subfield.coe_mul, mul_div_assoc]
  rfl

theorem generator (x : S) :
    ∃ g : stalk (rho x), (∀ m, ∃ a : Y.presheaf.stalk (rho x), m = a • g) ∧
      val _ g ∈ (sf x).range ∧ (val _ g)⁻¹ ∈ (sf x).range ∧ val _ g ≠ 0 := by
  obtain ⟨a, q, hd, eq⟩ := y_open_cover (rho x)
  have h : yTopLine.IsGenerator (rho x) (ν a) := eq ▸ yTop_isGenerator a q hd
  obtain ⟨_, g, hg, gen⟩ := h
  have e : val _ g = ψ a := by rw [val, hg, nu, mul_div_cancel_right₀ _ scale_ne]
  refine ⟨g, gen, ?_⟩
  rw [e]
  exact ⟨lift_local _ x q hd eq.symm _ (ψ_mem a), lift_local _ x q hd eq.symm _
    (ψ_inv_mem a), ψ_ne a⟩

theorem regular_val (x : S) (m : stalk (rho x)) : val _ m ∈ (sf x).range := by
  obtain ⟨g, gen, h, -⟩ := generator x
  obtain ⟨a, rfl⟩ := gen m
  rw [val_smul, ← pull]
  exact (sf x).range.mul_mem (RingHom.mem_range_self _ _) h

theorem realize (x : S) (z : L) (hz : z * scale ∈ M) (h : z ∈ (sf x).range) :
    ∃ m : stalk (rho x), val _ m = z := by
  obtain ⟨g, _, _, hi, ne⟩ := generator x
  obtain ⟨u, hu⟩ := (sf x).range.mul_mem h hi
  have mem : sf x u ∈ M := by
    change sf x u = z * (val _ g)⁻¹ at hu
    rw [hu, ← div_eq_mul_inv, ← mul_div_mul_right _ _ scale_ne,
      show val _ g * scale = (yFunctionFieldEquiv (yTopLine.ev _ g) : L) from
        div_mul_cancel₀ _ scale_ne]
    exact M.div_mem hz (yFunctionFieldEquiv _).property
  obtain ⟨r, hr⟩ := descend x u mem
  exact ⟨r • g, by rw [val_smul, hr, hu, mul_assoc, inv_mul_cancel₀ ne, mul_one]⟩

end
end Surfaces.Eff.OrderFive.Weight
