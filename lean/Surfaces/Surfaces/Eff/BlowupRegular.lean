/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RegularChart
public import Surfaces.Eff.BlowupTower
public import Surfaces.Eff.BlowupModification

/-! # Regular centres for successive point blowups -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

universe u

variable {X Y : Scheme.{u}} {g : X ⟶ Y} {y : Y}

private theorem LocalChart.regular [IsRegularLocalRing (Y.presheaf.stalk y)]
    (dim : ringKrullDim (Y.presheaf.stalk y) = 2) {x z : Y.presheaf.stalk y}
    (gen : maximalIdeal (Y.presheaf.stalk y) = Ideal.span {x,z})
    (c : LocalChart g y x) (p : PrimeSpectrum (Chart x)) (over : g (c.j p) = y) :
    let A := X.presheaf.stalk (c.j p)
    IsRegularLocalRing A ∧ (ringKrullDim A = 1 ∨ ringKrullDim A = 2) := by
  let u := algebraMap (Y.presheaf.stalk y) (Chart x)
  have ep : PrimeSpectrum.comap u p = closedPoint (Y.presheaf.stalk y) := by
    apply (Y.fromSpecStalk y).isEmbedding.injective
    change (Spec.map (CommRingCat.ofHom u) ≫ Y.fromSpecStalk y) p = _
    rw [← c.over, Scheme.fromSpecStalk_closedPoint]
    exact over
  have mem : u x ∈ p.asIdeal := by
    change x ∈ (PrimeSpectrum.comap u p).asIdeal
    rw [ep]
    exact TauCeti.IsLocalRing.mem_maximalIdeal_of_span_pair_eq_maximalIdeal gen.symm
  obtain ⟨reg, h⟩ := regular_chart dim gen p mem
  obtain ⟨e, -⟩ := c.compare p over ⊤
  refine ⟨IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime p.asIdeal) e.symm, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv e]
  exact h

theorem fibre_regular (y : Y) (cl : IsClosed {y})
    [IsRegularLocalRing (Y.presheaf.stalk y)] (dim : ringKrullDim (Y.presheaf.stalk y) = 2) :
    let I := (Y.fromSpecResidueField y).ker
    ∀ w : I.blowup, I.blowupToBase w = y →
      let A := I.blowup.presheaf.stalk w
      IsRegularLocalRing A ∧ (ringKrullDim A = 1 ∨ ringKrullDim A = 2) := by
  intro I w hw
  obtain ⟨a, b, gen⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal dim
  obtain ⟨c, d, cover⟩ := point_charts y cl gen.symm
  rcases cover w hw with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact c.regular dim gen.symm p hw
  · exact d.regular dim (z := a) (by rw [Set.pair_comm]; exact gen.symm) p hw

/-- Each nonprincipal point over the center is again regular of dimension two. -/
theorem fibre_center (y : Y) (cl : IsClosed {y}) [IsRegularLocalRing (Y.presheaf.stalk y)]
    (dim : ringKrullDim (Y.presheaf.stalk y) = 2) (I : Y.IdealSheafData) :
    let K := (Y.fromSpecResidueField y).ker
    ∀ w ∈ Above K.blowupToBase I y,
      IsRegularLocalRing (K.blowup.presheaf.stalk w) ∧
      ringKrullDim (K.blowup.presheaf.stalk w) = 2 := by
  intro K w hw
  obtain ⟨reg, h | h⟩ := fibre_regular y cl dim w hw.1
  · have := TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr h
    exact False.elim (hw.2 (IsPrincipalIdealRing.principal _))
  exact ⟨reg, h⟩

theorem off_center (y : Y) (cl : IsClosed {y}) :
    let K := (Y.fromSpecResidueField y).ker
    let g := K.blowupToBase
    Set.InjOn g {w | g w ≠ y} ∧ ∀ w, g w ≠ y → IsIso (g.stalkMap w) := by
  intro K f
  let U := K.support.compl
  have e : (K.support : Set Y) = {y} := (Y.fromSpecResidueField y).support_ker.trans
    (by rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
  have mem (w) (h : f w ≠ y) : w ∈ f ⁻¹ᵁ U :=
    fun m ↦ h (e ▸ m : f w ∈ ({y} : Set Y))
  have : IsIso (f ∣_ U) := inferInstanceAs (IsIso (K.blowupToBase ∣_ K.support.compl))
  constructor
  · intro w hw v hv eq
    exact congrArg Subtype.val ((f ∣_ U).homeomorph.injective
      (show (f ∣_ U) ⟨w, mem w hw⟩ = (f ∣_ U) ⟨v, mem v hv⟩ from Subtype.ext
        ((morphismRestrict_base_coe f U ⟨w, mem w hw⟩).trans
          (eq.trans (morphismRestrict_base_coe f U ⟨v, mem v hv⟩).symm))))
  intro w hw
  let a : (f ⁻¹ᵁ U).toScheme := ⟨w, mem w hw⟩
  have : IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f) := by rw [← morphismRestrict_ι]; infer_instance
  have s : IsIso (((f ⁻¹ᵁ U).ι ≫ f).stalkMap a) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at s
  have hi : IsIso ((f ⁻¹ᵁ U).ι.stalkMap a) := inferInstance
  have s2 : IsIso (f.stalkMap ((f ⁻¹ᵁ U).ι a) ≫ (f ⁻¹ᵁ U).ι.stalkMap a) := s
  exact IsIso.of_isIso_comp_right (f.stalkMap ((f ⁻¹ᵁ U).ι a)) ((f ⁻¹ᵁ U).ι.stalkMap a)

theorem normal_blowup [IsNormalScheme Y] (y : Y) (cl : IsClosed {y})
    [IsRegularLocalRing (Y.presheaf.stalk y)] (dim : ringKrullDim (Y.presheaf.stalk y) = 2) :
    IsNormalScheme (Y.fromSpecResidueField y).ker.blowup := by
  let K := (Y.fromSpecResidueField y).ker
  apply isNormalScheme_iff_forall_stalk.mpr
  intro w
  by_cases h : K.blowupToBase w = y
  · obtain ⟨reg, d⟩ := fibre_regular y cl dim w h
    have := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two
      (A := K.blowup.presheaf.stalk w) (by
        rcases d with e | e
        · rw [e]; decide
        · rw [e])
    exact ⟨inferInstance, inferInstance⟩
  have := (off_center y cl).2 w h
  let e := (asIso (K.blowupToBase.stalkMap w)).commRingCatIsoToRingEquiv
  exact ⟨Function.Injective.isDomain e.symm.toRingHom e.symm.injective,
    IsIntegrallyClosed.of_equiv e⟩

end Surfaces.Eff.QuadraticTransform
