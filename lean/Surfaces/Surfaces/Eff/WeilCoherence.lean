/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.OpenComparison
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation

/-! # Coherence of the order-bound sheaf of a Weil divisor -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open SchemeWeilDivisor Surfaces.Red.Canonical Surfaces.Red.Modification

namespace Surfaces.Eff.WeilCoherence

universe u

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
  [∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))]
  (D : SchemeWeilDivisor Y) {U : Y.Opens}

/-- Clear all failed order bounds at once with one power of the equation
of the principal open. -/
private theorem clear_orders [Nonempty U] {f : Γ(Y, U)} (hf : f ≠ 0) (z : Y.functionField)
    (hz : ∀ t : CodimensionOnePoint Y, (t : Y) ∈ Y.basicOpen f →
      z = 0 ∨ -D t ≤ Y.ord z (t : Y)) :
    ∃ (n : ℕ) (s : Γ(D.sheaf, U)), value D.sheafι U s = Y.germToFunctionField U f ^ n * z := by
  by_cases h : z = 0
  · exact ⟨0, 0, by simp [h]⟩
  obtain ⟨m, hm⟩ := ((finite_setOf_ord_lt D h).image
    (fun t : CodimensionOnePoint Y ↦ -D t - Y.ord z (t : Y))).bddAbove
  refine ⟨m.toNat, (divisor_value _ _ _).mpr fun t ht ↦ .inr ?_⟩
  have hn := Scheme.ord_germToFunctionField_nonneg f ht
  have ne := (map_ne_zero_iff _ (Y.germToFunctionField_injective U)).mpr hf
  rw [Scheme.ord_mul (pow_ne_zero _ ne) h, Scheme.ord_pow]
  by_cases good : -D t ≤ Y.ord z (t : Y)
  · exact good.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) hn))
  have pos : 1 ≤ Y.ord (Y.germToFunctionField U f) (t : Y) := by
    have nz : Y.ord (Y.germToFunctionField U f) (t : Y) ≠ 0 := fun eq ↦
      good (Or.resolve_left (hz t
        ((Scheme.ord_germToFunctionField_eq_zero_iff hf ht t.property).mp eq)) h)
    omega
  have le : -D t - Y.ord z (t : Y) ≤ m := hm ⟨t, lt_of_not_ge good, rfl⟩
  exact sub_le_iff_le_add.mp (le.trans ((Int.self_le_toNat _).trans
    (le_mul_of_one_le_right (by positivity) pos)))

/-- The valuation description commutes with localization at one function. -/
theorem quasi : D.sheaf.IsQuasicoherent := by
  apply D.sheaf.isQuasicoherent_iff_isLocalizedModule.mpr
  intro U _ f
  constructor
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact (D.sheaf.isUnit_algebraMap_end_basicOpen f).pow n
  · intro y
    by_cases hf : f = 0
    · refine ⟨⟨0, ⟨_, 1, rfl⟩⟩, ?_⟩
      simp [hf, Submonoid.smul_def]
    have hv : Nonempty (Y.basicOpen f) := by
      by_contra h
      exact hf (eq_zero_of_basicOpen_eq_bot f (bot_unique fun x hx ↦ (h ⟨⟨x, hx⟩⟩).elim))
    have : Nonempty U := ⟨⟨_, Y.basicOpen_le f hv.some.property⟩⟩
    obtain ⟨n, s, hs⟩ := clear_orders D hf (value D.sheafι _ y)
      ((divisor_value D _ _).mp ⟨y, rfl⟩)
    refine ⟨⟨s, ⟨_, n, rfl⟩⟩, ?_⟩
    change f ^ n • y = D.sheaf.basicOpenRestrict f s
    apply injective_value D _
    rw [basicOpenRestrict_apply, value_res, hs, basicOpen_smul_def, value_smul]
    have res := value_res (Scheme.toRationalFunctions Y) (homOfLE (Y.basicOpen_le f)) (f ^ n)
    erw [value_unit, value_unit] at res
    rw [map_pow (Y.germToFunctionField U).hom] at res
    exact congrArg (· * value D.sheafι _ y) res
  · intro x y eq
    by_cases hf : f = 0
    · exact ⟨⟨_, 1, rfl⟩, by simp [hf, Submonoid.smul_def]⟩
    have hv : Nonempty (Y.basicOpen f) := by
      by_contra h
      exact hf (eq_zero_of_basicOpen_eq_bot f (bot_unique fun x hx ↦ (h ⟨⟨x, hx⟩⟩).elim))
    have : Nonempty U := ⟨⟨_, Y.basicOpen_le f hv.some.property⟩⟩
    have h := congrArg (value D.sheafι (Y.basicOpen f)) eq
    rw [basicOpenRestrict_apply, basicOpenRestrict_apply, value_res, value_res] at h
    exact ⟨1, by rw [injective_value D U h]⟩

/-- On an affine chart, any nonzero section on a smaller open can be
cleared to get a nonzero section on the chart. -/
theorem nonzero [Nonempty U] (hu : IsAffineOpen U) :
    ∃ s, value D.sheafι U s ≠ 0 := by
  by_cases h : ∃ j : CodimensionOnePoint Y, (j : Y) ∈ U
  · obtain ⟨j, hj⟩ := h
    obtain ⟨V, _, m, s, hs⟩ := OpenComparison.sharp D j hj
    have : Nonempty V := ⟨⟨_, m⟩⟩
    obtain ⟨f, le, mem⟩ := hu.exists_basicOpen_le ⟨j, m⟩ hj
    have hf : f ≠ 0 := fun eq ↦ by simp [eq] at mem
    obtain ⟨n, a, ha⟩ := clear_orders D hf (value D.sheafι V s)
      (fun t ht ↦ (divisor_value D V _).mp ⟨s, rfl⟩ t (le ht))
    exact ⟨a, ha.symm ▸ mul_ne_zero (pow_ne_zero n
      ((map_ne_zero_iff _ (Y.germToFunctionField_injective U)).mpr hf)) hs.1⟩
  obtain ⟨a, ha⟩ := (divisor_value D U 1).mpr fun t ht ↦ (h ⟨t, ht⟩).elim
  exact ⟨a, ha.symm ▸ one_ne_zero⟩

variable [IsNormalScheme Y]

/-- Multiplication by a nonzero section of the opposite divisor embeds
the module of sections in the ring of the affine chart. -/
theorem finite_sections (hu : IsAffineOpen U) : Module.Finite Γ(Y, U) Γ(D.sheaf, U) := by
  by_cases h : Nonempty U
  · have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hu⟩
    obtain ⟨s, hs⟩ := nonzero (-D) hu
    let z := value (-D).sheafι U s
    let g := Algebra.linearMap Γ(Y, U) Y.functionField
    let l := (LinearMap.mulLeft Γ(Y, U) z).comp (value D.sheafι U)
    have reg (a : Γ(D.sheaf, U)) : l a ∈ g.range := by
      obtain ⟨r, hr⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isIntegrallyClosed
        (U := U) (f := z * value D.sheafι U a) (fun _ _ ↦ inferInstance) (by
          intro t ht
          by_cases ha : value D.sheafι U a = 0
          · simp [ha]
          have hz := ((divisor_value (-D) U z).mp ⟨s, rfl⟩ t ht).resolve_left hs
          have hy := ((divisor_value D U _).mp ⟨a, rfl⟩ t ht).resolve_left ha
          rw [Scheme.ord_mul (show z ≠ 0 from hs) ha]
          simp only [Finsupp.neg_apply, neg_neg] at hz
          omega)
      exact ⟨r, hr⟩
    refine Module.Finite.of_injective (l.codRestrict g.range reg) fun a b e ↦ ?_
    exact injective_value D U (mul_left_cancel₀ hs (congrArg Subtype.val e))
  have bot : U = ⊥ := bot_unique fun x hx ↦ (h ⟨⟨x, hx⟩⟩).elim
  have := Scheme.subsingleton_rationalFunctions U bot
  exact Module.Finite.of_surjective (0 : Γ(Y, U) →ₗ[Γ(Y, U)] Γ(D.sheaf, U))
    fun _ ↦ ⟨0, D.sheafι_app_injective U (Subsingleton.elim _ _)⟩

/-- A Weil divisor on a normal Noetherian integral scheme has a coherent sheaf. -/
theorem coherent : D.sheaf.IsFinitePresentation := by
  have := quasi D
  refine isFinitePresentation_of_isFinitePresentation_restrict _
    (fun U : Y.affineOpens ↦ U.val) (iSup_affineOpens_eq_top Y) fun U ↦ ?_
  apply (isFinitePresentation_restrict_iff_of_isIso _ U.property.isoSpec.inv).mp
  let R := Γ(Y, U.val)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  have : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
  let N := D.sheaf.restrict U.property.fromSpec
  have := finite_sections D U.property
  have : Module.Finite R (moduleSpecΓFunctor.obj N) := by
    convert! Module.Finite.equiv (D.sheaf.fromSpecSectionsEquiv U.property)
  have : Module.FinitePresentation R (moduleSpecΓFunctor.obj N) :=
    Module.finitePresentation_of_finite _ _
  exact (SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_of_iso
    ((@asIso _ _ _ _ N.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent N)) ≪≫
      (restrictFunctorComp U.property.isoSpec.inv U.val.ι).app D.sheaf)
    (isFinitePresentation_tilde (moduleSpecΓFunctor.obj N))

end Surfaces.Eff.WeilCoherence
