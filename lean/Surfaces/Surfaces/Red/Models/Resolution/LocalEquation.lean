/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.Orders
public import Surfaces.Red.Canonical.CartierTwist
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-! # Local equations of the Cartier pullback, including at exceptional primes -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open SchemeWeilDivisor WeilDivisor
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

namespace Surfaces.Red.Modification

open Canonical

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem pullback_generator {M : Y.Modules} [M.IsQuasicoherent]
    {U : Y.Opens} (hu : IsAffineOpen U) {V : X.Opens} (hv : IsAffineOpen V)
    (le : V ≤ f ⁻¹ᵁ U) (s : Γ(M, U)) (gen : ∀ t : Γ(M, U), ∃ r : Γ(Y, U), r • s = t) :
    ∀ t : Γ((pullback f).obj M, V), ∃ r : Γ(X, V), r • f.pullbackSectionsLE M U V le s = t := by
  let _ := (f.appLE U V le).hom.toAlgebra
  let _ : Module Γ(Y, U) Γ((pullback f).obj M, V) :=
    Module.compHom _ (algebraMap Γ(Y, U) Γ(X, V))
  have : IsScalarTower Γ(Y, U) Γ(X, V) Γ((pullback f).obj M, V) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let φ : Γ(M, U) →ₗ[Γ(Y, U)] Γ((pullback f).obj M, V) :=
    { toFun := f.pullbackSectionsLE M U V le
      map_add' := map_add _
      map_smul' := fun a t ↦ (f.pullbackSectionsLE M U V le).map_smulₛₗ a t }
  have bc := f.isBaseChange_pullbackSectionsLE M hu hv le (fun _ ↦ rfl) φ (fun _ ↦ rfl)
  intro t
  refine bc.inductionOn t ?_ ?_ ?_
  · intro x
    obtain ⟨r, rfl⟩ := gen x
    exact ⟨f.appLE U V le r, ((f.pullbackSectionsLE M U V le).map_smulₛₗ r s).symm⟩
  · rintro a _ ⟨r, rfl⟩
    exact ⟨a * r, mul_smul _ _ _⟩
  · rintro _ _ ⟨r, rfl⟩ ⟨u, rfl⟩
    exact ⟨r + u, add_smul _ _ _⟩

variable [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
  [dx : ∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X))]
  [dy : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))]
  {D : SchemeWeilDivisor Y} {R : SchemeWeilDivisor X}

/-- A local equation gives a generator whose rational value is its inverse. -/
theorem equation_generator [IsNormalScheme Y] (Q : Scheme.CartierDivisor Y)
    {U : Y.Opens} [Nonempty U] (a : Y.functionFieldˣ)
    (eq : Scheme.rationalUnitClass Y U (Additive.ofMul a) = Q |_ U) :
    ∃ s : Γ(Q.toWeilDivisor.sheaf, U),
      value Q.toWeilDivisor.sheafι U s = (a : Y.functionField)⁻¹ ∧
      ∀ t : Γ(Q.toWeilDivisor.sheaf, U), ∃ r : Γ(Y, U), r • s = t := by
  have ord (j : CodimensionOnePoint Y) (m : (j : Y) ∈ U) :
      Q.toWeilDivisor j = Y.ord (a : Y.functionField) (j : Y) :=
    coeff_toWeilDivisor_eq_ord Q j m a eq
  obtain ⟨s, hs⟩ := (divisor_value Q.toWeilDivisor U (a : Y.functionField)⁻¹).mpr (by
    intro j m
    right
    rw [Scheme.ord_inv, ord j m])
  refine ⟨s, hs, fun t ↦ ?_⟩
  let z := value Q.toWeilDivisor.sheafι U t
  have nonneg (j : CodimensionOnePoint Y) (m : (j : Y) ∈ U) :
      0 ≤ Y.ord (z * (a : Y.functionField)) (j : Y) := by
    rcases (divisor_value Q.toWeilDivisor U z).mp ⟨t, rfl⟩ j m with h | h
    · simp [h]
    by_cases nz : z = 0
    · simp [nz]
    rw [Scheme.ord_mul nz a.ne_zero, ← ord j m]
    omega
  obtain ⟨r, hr⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isIntegrallyClosed
    (fun _ _ ↦ inferInstance) nonneg
  refine ⟨r, injective_value _ _ ?_⟩
  rw [value_smul, hr, hs, mul_inv_cancel_right₀ a.ne_zero]

theorem order_of_generator [IsDominant f] {U : Y.Opens} [Nonempty U] (hu : IsAffineOpen U)
    [D.sheaf.IsQuasicoherent] (e : (pullback f).obj D.sheaf ≅ R.sheaf)
    (hr : R.IsLocallyPrincipal) (s : Γ(D.sheaf, U))
    (gen : ∀ t : Γ(D.sheaf, U), ∃ r : Γ(Y, U), r • s = t)
    (i : CodimensionOnePoint X) (hi : f (i : X) ∈ U) :
    X.ord (value R.sheafι (f ⁻¹ᵁ U) (transport f e U s)) (i : X) = -R i := by
  obtain ⟨W, hw, min⟩ := local_generator hr (i : X)
  let T := W ⊓ f ⁻¹ᵁ U
  obtain ⟨_, ⟨V, hv, rfl⟩, mem, sub⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show (i : X) ∈ T from ⟨hw, hi⟩) T.isOpen
  replace hv : IsAffineOpen V := hv
  have : Nonempty V := ⟨⟨_, mem⟩⟩
  have le : V ≤ f ⁻¹ᵁ U := fun _ m ↦ (sub m).2
  obtain ⟨t, nz, ht⟩ := min V (fun _ m ↦ (sub m).1)
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app V)).2 t
  obtain ⟨r, rfl⟩ := pullback_generator f hu hv le s gen w
  let z := value R.sheafι (f ⁻¹ᵁ U) (transport f e U s)
  have mul : value R.sheafι V t = X.germToFunctionField V r * z := by
    rw [← hw, Hom.app_smul, value_smul, Scheme.Hom.pullbackSectionsLE_apply, natural, value_res]
    rfl
  rw [mul] at nz
  have nt := right_ne_zero_of_mul nz
  have low := ((divisor_value R (f ⁻¹ᵁ U) z).mp ⟨transport f e U s, rfl⟩ i hi).resolve_left nt
  have high := ht i mem
  rw [mul, Scheme.ord_mul (left_ne_zero_of_mul nz) nt] at high
  have nn : 0 ≤ X.ord (X.germToFunctionField V r) (i : X) :=
    regular_order i ⟨_, X.algebraMap_germ_eq_germToFunctionField mem r⟩
  change X.ord z (i : X) = _
  omega

/-- All coefficients of the total transform are the orders of the pulled-back
local equations, including those whose centers have codimension two. -/
theorem total_orders [IsModification f] [IsNormalScheme Y] (Q : Scheme.CartierDivisor Y)
    (hr : R.IsLocallyPrincipal) (e : (pullback f).obj Q.toWeilDivisor.sheaf ≅ R.sheaf) :
    ∃ c : X.functionFieldˣ, ∀ (i : CodimensionOnePoint X) (a : Y.functionFieldˣ),
      Q.IsLocalEquationAt (f (i : X)) a →
      R i + X.ord (c : X.functionField) (i : X) =
        X.ord (f.functionFieldMap.hom (a : Y.functionField)) (i : X) := by
  have : Q.toWeilDivisor.sheaf.IsQuasicoherent :=
    (_root_.SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      (Canonical.Normal.sheafIsoToWeilDivisor Q) (by infer_instance)
  obtain ⟨c, scalar⟩ := rational_scalar f e (isLocallyPrincipal_toWeilDivisor Q)
  refine ⟨c, fun i a eq ↦ ?_⟩
  obtain ⟨V, hv, he⟩ := isLocalEquationAt_iff.mp eq
  obtain ⟨_, ⟨U, hu, rfl⟩, mem, le⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hv V.isOpen
  have : Nonempty V := ⟨⟨_, hv⟩⟩
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  obtain ⟨s, hs, gen⟩ := equation_generator Q (U := U) a (rationalUnitClass_eq_of_le le he)
  have eq := order_of_generator f (U := U) hu e hr s gen i mem
  have nz := (map_ne_zero_iff f.functionFieldMap.hom f.functionFieldMap.hom.injective).mpr a.ne_zero
  rw [scalar, hs, map_inv₀, Scheme.ord_mul (inv_ne_zero nz) c.ne_zero, Scheme.ord_inv] at eq
  omega

end Surfaces.Red.Modification
