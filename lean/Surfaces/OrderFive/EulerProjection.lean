/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import Eff.YStalks
import Eff.AtlasEuler

/-! # The Euler projection on the characteristic-five quotient -/

open Red61 Red61.Fields Red61.Charts Red61.Contraction Red61.AffineGluing
open AlgebraicGeometry CategoryTheory Eff

namespace Surfaces.Eff.OrderFive

noncomputable section
set_option backward.isDefEq.respectTransparency false

private local instance : CommRing S.functionField :=
  (inferInstance : Field S.functionField).toCommRing
private local instance : Algebra ell S.functionField := functionFieldAlgebra ell sToBase
private local instance : CommRing Y.functionField :=
  (inferInstance : Field Y.functionField).toCommRing
private local instance : Algebra ell Y.functionField := functionFieldAlgebra ell yToBase

/-- Projection to weight zero, using D⁵ = D. -/
def mean : L →+ M where
  toFun x := ⟨x - invariantEuler (invariantEuler (invariantEuler (invariantEuler x))), by
    change invariantEuler _ = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (Derivation.congr_fun invariantEuler_fifth x).symm⟩
  map_zero' := by apply Subtype.ext; change (0 : L) - _ = 0; simp only [map_zero, sub_zero]
  map_add' x y := by
    apply Subtype.ext
    change x + y - _ = (x - _) + (y - _)
    simp only [map_add]
    abel

theorem mean_mul (a : M) (x : L) : mean (a * x) = a * mean x := by
  have h : invariantEuler a = 0 := a.property
  have m (z : L) : invariantEuler (a * z) = a * invariantEuler z := by
    rw [Derivation.leibniz, h]
    simp only [smul_eq_mul, mul_zero, add_zero]
  apply Subtype.ext
  change (a : L) * x - _ = (a : L) * (x - _)
  simp only [m, mul_sub]

theorem stable (i : Fin 4) (x : quotientAtlas.ring i) : mean x ∈ yAtlas.ring i := by
  have d {z : L} (h : z ∈ quotientAtlas.ring i) :=
    invariantEuler_preserves_sChart i ⟨z,h⟩
  exact (quotientAtlas.ring i).sub_mem x.property (d (d (d (d x.property))))

def inclusion (i : Fin 4) : CommRingCat.of (yAtlas.ring i) ⟶
    CommRingCat.of (quotientAtlas.ring i) :=
  CommRingCat.ofHom (FrobeniusDescent.embed M
    ((quotientAtlas.ring i).restrictScalars ell)).toRingHom

theorem square (i : Fin 4) : quotientAtlas.chartInclusion i ≫ rho =
    Spec.map (inclusion i) ≫ yAtlas.chartInclusion i :=
  AtlasDescent.chartInclusion_quotientMap (R := ell) quotientAtlas M 5 fifth_power_in_M i

theorem generic_chart (i : Fin 4) :
    Spec.map (inclusion i) (genericPoint (quotientAtlas.chart i)) =
      genericPoint (yAtlas.chart i) :=
  specMap_generic_of_injective _ fun _ _ h ↦ Subtype.ext (Subtype.ext
    (congrArg (fun x : quotientAtlas.ring i ↦ (x : L)) h))

theorem generic : rho (genericPoint S) = genericPoint Y := by
  let i : Fin 4 := 0
  exact (congrArg rho (genericPoint_eq_of_isOpenImmersion
    (quotientAtlas.chartInclusion i)).symm).trans
    ((congrArg (fun f : quotientAtlas.chart i ⟶ Y ↦ f (genericPoint (quotientAtlas.chart i)))
      (square i)).trans ((congrArg (yAtlas.chartInclusion i) (generic_chart i)).trans
        (genericPoint_eq_of_isOpenImmersion (yAtlas.chartInclusion i))))

theorem field_map (x : Y.functionField) :
    sFunctionFieldEquiv (genericFieldMap rho generic x) = (yFunctionFieldEquiv x : L) := by
  have : IsFractionRing (quotientAtlas.ring (0 : Fin 4)) L := invariantChart_isFractionRing 0
  have e := quotientAtlas.functionFieldMap_compat yAtlas rho generic (0 : Fin 4) (0 : Fin 4)
    (inclusion 0) (generic_chart 0) (square 0) M.subtype (fun _ ↦ rfl)
  rw [s_chart_field_identification, y_chart_field_identification] at e
  exact DFunLike.congr_fun e x

def project : S.functionField →+ Y.functionField :=
  yFunctionFieldEquiv.symm.toRingEquiv.toAddEquiv.toAddMonoidHom.comp
    (mean.comp sFunctionFieldEquiv.toRingEquiv.toAddEquiv.toAddMonoidHom)

theorem project_spec (x : S.functionField) :
    yFunctionFieldEquiv (project x) = mean (sFunctionFieldEquiv x) :=
  yFunctionFieldEquiv.apply_symm_apply _

private theorem fraction (i : Fin 4) (p : PrimeSpectrum (quotientAtlas.ring i)) (x : S)
    (hx : x = quotientAtlas.chartInclusion i p) (v : S.presheaf.stalk x) :
    ∃ (r b : quotientAtlas.ring i), b ∉ p.asIdeal ∧
      sFunctionFieldEquiv (algebraMap (S.presheaf.stalk x) S.functionField v) * (b : L) = r := by
  have : IsFractionRing (quotientAtlas.ring (0 : Fin 4)) L := invariantChart_isFractionRing 0
  have := atlas_chart_isFractionRing quotientAtlas (0 : Fin 4) i
  let := (quotientAtlas.chartToStalkAt i p x hx).toAlgebra
  have := quotientAtlas.chartToStalkAt_isLocalization i p x hx
  obtain ⟨⟨r,b⟩,he⟩ := IsLocalization.surj p.asIdeal.primeCompl v
  refine ⟨r,b,b.property,?_⟩
  let j := sFunctionFieldEquiv.toRingEquiv.toRingHom.comp
    (algebraMap (S.presheaf.stalk x) S.functionField)
  have e (a : quotientAtlas.ring i) : j (algebraMap (quotientAtlas.ring i)
      (S.presheaf.stalk x) a) = (a : L) :=
    quotientAtlas.chartToStalkAt_embedding i p x hx _ (s_chart_field_identification i) a
  have h := congrArg j he
  rw [map_mul,e,e] at h
  exact h

/-- Clear the denominator by its fifth power, which is invariant. -/
theorem regular (x : S) (v : S.presheaf.stalk x) :
    project (algebraMap (S.presheaf.stalk x) S.functionField v) ∈
      (algebraMap (Y.presheaf.stalk (rho x)) Y.functionField).range := by
  obtain ⟨i,p,hp⟩ := quotientAtlas.chartInclusion_cover x
  change Fin 4 at i
  obtain ⟨r,b,hb,he⟩ := fraction i p x hp.symm v
  let q : PrimeSpectrum (yAtlas.ring i) := PrimeSpectrum.comap (inclusion i).hom p
  have hy : rho x = yAtlas.chartInclusion i q :=
    (congrArg rho hp.symm).trans (congrArg (fun f : quotientAtlas.chart i ⟶ Y ↦ f p) (square i))
  let d : yAtlas.ring i := ⟨⟨(b : L)^5, fifth_power_in_M _⟩,
    (quotientAtlas.ring i).pow_mem b.property 5⟩
  have hd : d ∉ q.asIdeal := p.asIdeal.primeCompl.pow_mem hb 5
  let t := r * b^4
  let a : yAtlas.ring i := ⟨mean t, stable i t⟩
  let z := sFunctionFieldEquiv (algebraMap (S.presheaf.stalk x) S.functionField v)
  have eq : mean z * (d : M) = (a : M) := by
    rw [mul_comm, ← mean_mul]
    change mean ((b : L)^5 * z) = mean ((r : L) * (b : L)^4)
    rw [mul_comm, show (b : L)^5 = b * (b : L)^4 from pow_succ' _ 4, ← mul_assoc]
    exact congrArg (fun w : L ↦ mean (w * b^4)) he
  let w := yAtlas.chartToStalkAt i q (rho x) hy
  let := w.toAlgebra
  have := yAtlas.chartToStalkAt_isLocalization i q (rho x) hy
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units
    (Y.presheaf.stalk (rho x)) (⟨d,hd⟩ : q.asIdeal.primeCompl))
  let j := yFunctionFieldEquiv.toRingEquiv.toRingHom.comp
    (algebraMap (Y.presheaf.stalk (rho x)) Y.functionField)
  have e (c : yAtlas.ring i) : j (w c) = (c : M) :=
    yAtlas.chartToStalkAt_embedding i q _ hy _ (y_chart_field_identification i) c
  refine ⟨w a * u, yFunctionFieldEquiv.injective ?_⟩
  rw [project_spec]
  change j (w a * u) = mean z
  rw [map_mul, e, ← eq, ← e d, mul_assoc, ← map_mul, show w d * u = 1 from hu, map_one, mul_one]

theorem project_one : project 1 = 1 := by
  apply yFunctionFieldEquiv.injective
  rw [project_spec, map_one sFunctionFieldEquiv, map_one yFunctionFieldEquiv]
  apply Subtype.ext
  change (1 : L) - _ = 1
  simp only [Derivation.map_one_eq_zero, map_zero, sub_zero]

theorem project_scalar (a : Y.functionField) (b : S.functionField) :
    project (genericFieldMap rho generic a * b) = a * project b := by
  apply yFunctionFieldEquiv.injective
  rw [project_spec, map_mul, field_map, mean_mul, map_mul, project_spec]

end
end Surfaces.Eff.OrderFive
