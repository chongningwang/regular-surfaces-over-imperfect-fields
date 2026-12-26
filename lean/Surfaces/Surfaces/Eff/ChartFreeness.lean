/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PrincipalTransform
public import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import Surfaces.Eff.ProjectiveExtension

/-! # A freeness test for the dualizing module on the modifying surface -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace Surfaces.Eff

universe u

noncomputable def chartIdeal {Y : Scheme.{u}} {U : Y.Opens} (h : IsAffineOpen U)
    (I : Ideal Γ(Y, U)) : Y.IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop (X := Spec Γ(Y, U))
    (I.map (Scheme.ΓSpecIso Γ(Y, U)).inv.hom)).map h.fromSpec

theorem chartIdeal_restrict {Y : Scheme.{u}} [IsNoetherian Y] {U : Y.Opens}
    (h : IsAffineOpen U) (I : Ideal Γ(Y, U)) :
    (chartIdeal h I).comap h.fromSpec = Scheme.IdealSheafData.ofIdealTop
      (I.map (Scheme.ΓSpecIso Γ(Y, U)).inv.hom) :=
  Scheme.IdealSheafData.comap_map_of_isOpenImmersion _ _

theorem chartIdeal_ne_bot {Y : Scheme.{u}} [IsNoetherian Y] {U : Y.Opens}
    (h : IsAffineOpen U) {I : Ideal Γ(Y, U)} (nz : I ≠ ⊥) : chartIdeal h I ≠ ⊥ := by
  intro e
  have a := chartIdeal_restrict h I
  rw [e, Scheme.IdealSheafData.comap_bot, eq_comm, Scheme.IdealSheafData.ofIdealTop_eq_bot_iff,
    Ideal.map_eq_bot_iff_of_injective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso Γ(Y, U)).inv).injective] at a
  exact nz a

variable {V Y Z : Scheme.{u}} {U : Y.Opens}

theorem affine_total_transform {R : Type u} [CommRing R] (I : Ideal R)
    (q : V ⟶ Spec (.of R)) (x : V) :
    let J := ofIdealTop (X := Spec (.of R)) (I.map (Scheme.ΓSpecIso (.of R)).inv.hom)
    (J.comap q).stalkIdeal x = I.map (Spec.preimage (V.fromSpecStalk x ≫ q)).hom := by
  have e : I = Ideal.span (Set.range (Subtype.val : I → R)) := by
    rw [Subtype.range_coe, Ideal.span_eq]
  intro J
  unfold J
  conv_lhs => rw [e]
  rw [coordinate_ideal]
  conv_rhs => rw [e, Ideal.map_span]
  rw [Set.range_comp]

theorem principal_chart_transform [IsNoetherian Y] (h : IsAffineOpen U) (I : Ideal Γ(Y, U))
    (g : Z ⟶ Y) (eff : ((chartIdeal h I).comap g).IsEffectiveCartier)
    (j : V ⟶ Z) [IsOpenImmersion j] (q : V ⟶ Spec Γ(Y, U))
    (sq : j ≫ g = q ≫ h.fromSpec) (x : V) :
    (I.map (Spec.preimage (V.fromSpecStalk x ≫ q)).hom).IsPrincipal := by
  have loc := eff.comap j
  rw [← comap_comp, sq, comap_comp, chartIdeal_restrict] at loc
  obtain ⟨A, hx, a, _, eq⟩ := (isEffectiveCartier_iff _).mp loc x
  rw [← affine_total_transform, stalkIdeal_eq_map _ A x hx, eq, Ideal.map_span]
  rw [Set.image_singleton]
  exact ⟨_, rfl⟩

theorem chart_stalk_injective {R : CommRingCat.{u}} [IsDomain R] [IsIntegral V]
    (q : V ⟶ Spec R) [IsDominant q] (x : V) :
    Function.Injective (Spec.preimage (V.fromSpecStalk x ≫ q)).hom := by
  let t := Spec.map (V.presheaf.stalkSpecializes (genericPoint_specializes x))
  have : IsDominant (t ≫ V.fromSpecStalk x) := by
    unfold t
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    infer_instance
  have := IsDominant.of_comp t (V.fromSpecStalk x)
  apply (isSchemeTheoreticallyDominant_SpecMap_iff _).mp
  rw [Spec.map_preimage]
  exact .of_isDominant _

/-- Once the comparison generates a nonzero torsion-free stalk upstairs,
the Cartier transform forces this stalk to be free on one generator. -/
theorem free_on_principal_chart [IsNoetherian Y] [IsIntegral Y] [Nonempty U]
    [IsIntegral V] (h : IsAffineOpen U) (I : Ideal Γ(Y, U)) (nz : I ≠ ⊥)
    (g : Z ⟶ Y) (eff : ((chartIdeal h I).comap g).IsEffectiveCartier)
    (j : V ⟶ Z) [IsOpenImmersion j] (q : V ⟶ Spec Γ(Y, U)) [IsDominant q]
    (sq : j ≫ g = q ≫ h.fromSpec) (x : V)
    {T : Type u} [AddCommGroup T] [Module (V.presheaf.stalk x) T] [Nontrivial T]
    [Module.IsTorsionFree (V.presheaf.stalk x) T]
    (a : I → T)
    (lin : ∀ (r : Γ(Y, U)) (z : I),
      a (r • z) = (Spec.preimage (V.fromSpecStalk x ≫ q)).hom r • a z)
    (gen : Submodule.span (V.presheaf.stalk x) (Set.range a) = ⊤) :
    Nonempty (V.presheaf.stalk x ≃ₗ[V.presheaf.stalk x] T) :=
  principal_transform_free _ (chart_stalk_injective q x) I nz
    (principal_chart_transform h I g eff j q sq x) a lin gen

end Surfaces.Eff
