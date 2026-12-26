/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.WeightStalk

/-! # Reading the torus in the function field -/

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

instance : Nonempty center := by
  rw [center_eq]
  exact ⟨⟨torusMap (genericPoint _), _, rfl⟩⟩

def rat (V : S.Opens) [Nonempty V] : Γ(S, V) →+* L :=
  sFunctionFieldEquiv.toRingEquiv.toRingHom.comp (S.germToFunctionField V).hom

theorem rat_germ {V : S.Opens} [Nonempty V] {x : S} (hx : x ∈ V) (r : Γ(S, V)) :
    sf x (S.presheaf.germ V x hx r) = rat V r :=
  congrArg sFunctionFieldEquiv (S.algebraMap_germ_eq_germToFunctionField hx r)

theorem rat_res {V W : S.Opens} [Nonempty V] [Nonempty W] (i : W ≤ V) (r : Γ(S, V)) :
    rat W (S.presheaf.map (homOfLE i).op r) = rat V r :=
  congrArg sFunctionFieldEquiv
    (S.presheaf.germ_res_apply (homOfLE i) _ (Scheme.genericPoint_mem W) r)

local instance (i : Fin 4) : IsOpenImmersion (quotientAtlas.chartInclusion i) :=
  quotientAtlas.chartInclusion_open i

private theorem spec_germ (A : CommRingCat.{0}) (p : PrimeSpectrum A) (a : A) :
    (Spec A).presheaf.germ ⊤ p trivial ((Scheme.ΓSpecIso A).inv a) =
      (Spec.stalkIso A p).inv (algebraMap A (Localization.AtPrime p.asIdeal) a) :=
  (ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv (R := A) (x := p)) a).symm

private theorem chart_germ {k F : Type} [Field k] [Field F] [Algebra k F]
    (D : PrincipalAtlas k F) (i : D.Index) [IsOpenImmersion (D.chartInclusion i)]
    (p : PrimeSpectrum (D.ring i)) (a : D.ring i) :
    (D.chartInclusion i).stalkMap p (D.chartToStalkAt i p _ rfl a) =
      (Spec (.of (D.ring i))).presheaf.germ ⊤ p trivial
        ((Scheme.ΓSpecIso (.of (D.ring i))).inv a) := by
  rw [spec_germ]
  exact Iso.inv_hom_id_apply (asIso ((D.chartInclusion i).stalkMap p)) _

theorem chart_value (a : R 0) :
    ∃ r : Γ(S, center), (readEquiv r : L) = a ∧ rat center r = a := by
  let f := quotientAtlas.chartInclusion (0 : Fin 4)
  let V := U 0
  have h : ⊤ ≤ f ⁻¹ᵁ V := fun p _ ↦ ⟨p, rfl⟩
  let A := CommRingCat.of (R 0)
  obtain ⟨s, hs⟩ := read_onto f V rfl h ((Scheme.ΓSpecIso A).inv a)
  let i : center ≤ V := center_le 0
  refine ⟨S.presheaf.map (homOfLE i).op s, ?_, ?_⟩
  · have h' := (top_le center_eq.ge).trans (torusMap.preimage_mono i)
    have e := factor f torusMap (leB 0) rfl V h h'
    change (readMap _ : L) = _
    unfold readMap
    rw [← ConcreteCategory.comp_apply, ← Category.assoc, Scheme.Hom.map_appLE, e,
      ConcreteCategory.comp_apply, hs, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
    rfl
  · let p : PrimeSpectrum A := genericPoint (Spec A)
    have hp : f p ∈ V := ⟨p, rfl⟩
    have : Nonempty V := ⟨⟨_, hp⟩⟩
    have : IsFractionRing (quotientAtlas.ring (0 : Fin 4)) L := invariantChart_isFractionRing 0
    rw [rat_res, ← rat_germ hp]
    have eq : S.presheaf.germ V (f p) hp s =
        quotientAtlas.chartToStalkAt (0 : Fin 4) p _ rfl a := by
      apply (ConcreteCategory.bijective_of_isIso (f.stalkMap p)).injective
      rw [Scheme.Hom.germ_stalkMap_apply]
      have g := (Spec A).presheaf.germ_res_apply (homOfLE h) p (show p ∈ ⊤ from trivial)
        (f.app V s)
      change (Spec A).presheaf.germ ⊤ p _ (f.appLE V ⊤ h s) = _ at g
      rw [hs] at g
      exact g.symm.trans (chart_germ quotientAtlas (0 : Fin 4) p a).symm
    rw [eq]
    exact quotientAtlas.chartToStalkAt_embedding (0 : Fin 4) p _ rfl _
      (s_chart_field_identification 0) a

theorem rat_read (r : Γ(S, center)) : rat center r = (readEquiv r : L) := by
  have : IsFractionRing (R 0) L := invariantChart_isFractionRing 0
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (R 0) (readEquiv r : L)
  have ne : (b : L) ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero hb (Subtype.ext h)
  obtain ⟨u, hu, eu⟩ := chart_value a
  obtain ⟨v, hv, ev⟩ := chart_value b
  have eq : r * v = u := by
    apply readEquiv.injective
    apply Subtype.ext
    rw [map_mul]
    change (readEquiv r : L) * _ = _
    rw [hv, hu]
    exact ((eq_div_iff ne).mp e.symm)
  apply mul_right_cancel₀ ne
  conv_lhs => rhs; rw [← ev]
  rw [← map_mul, eq, eu]
  exact ((eq_div_iff ne).mp e.symm).symm

end
end Surfaces.Eff.OrderFive.Weight
