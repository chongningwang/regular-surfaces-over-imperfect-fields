/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TwistDatum
public import Surfaces.Eff.DoubleCoordinate

/-! # Orders of a pulled-back torsion equation

The rational equation becomes a p-th power up to a constant precisely
when the line trivializes on a proper normal model with exact constants.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.CartierDivisor Canonical

namespace Twist

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
  [IsNoetherian Y] [IsNormalScheme X] [IsNormalScheme Y] {p : ℕ} {L : LineBundleClass X}

omit [IsNormalScheme X] in
theorem unit_order {U : X.Opens} [Nonempty U] (i : CodimensionOnePoint X)
    (hi : (i : X) ∈ U) (r : Γ(X, U)ˣ) :
    X.ord (X.germToFunctionField U r.val) (i : X) = 0 := by
  have pos (s : Γ(X, U)) : 0 ≤ X.ord (X.germToFunctionField U s) (i : X) :=
    regular_order i ⟨X.presheaf.germ U i hi s, X.algebraMap_germ_eq_germToFunctionField hi s⟩
  have neg := pos r.inv
  have eq : X.germToFunctionField U r.inv = (X.germToFunctionField U r.val)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, r.inv_val, map_one])
  rw [eq, Scheme.ord_inv, neg_nonneg] at neg
  exact le_antisymm neg (pos _)

omit [IsNormalScheme X] in
theorem principal_coeff (a : X.functionFieldˣ) (i : CodimensionOnePoint X) :
    (Scheme.principalCartierDivisor X a).toWeilDivisor i =
      X.ord (a : X.functionField) (i : X) :=
  local_equation_ord _ _ (isLocalEquationAt_principalCartierDivisor _ a)

namespace Datum

variable (d : Datum p L) (j : Y ⟶ X) [IsDominant j]

theorem orders :
    ∃ P : Scheme.CartierDivisor Y, P.toLineBundleClass = (pullback j L)⁻¹ ∧
      ∀ i : CodimensionOnePoint Y, Y.ord (j.functionFieldMap.hom d.a) (i : Y) =
        (p : ℤ) * P.toWeilDivisor i := by
  obtain ⟨P, eq, ord⟩ := dominant_pullback j d.D
  refine ⟨P, by rw [eq, d.rep, pullback_inv], fun i ↦ ?_⟩
  obtain ⟨U, hx, _, u, r, he, hr⟩ := d.frame (j i)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  let R := Units.map (j.app U).hom.toMonoidHom r
  have nz : Y.germToFunctionField (j ⁻¹ᵁ U) R.val ≠ 0 :=
    (R.isUnit.map (Y.germToFunctionField (j ⁻¹ᵁ U)).hom).ne_zero
  have e : j.functionFieldMap.hom (X.germToFunctionField U r.val) =
      Y.germToFunctionField (j ⁻¹ᵁ U) R.val :=
    ConcreteCategory.congr_hom (j.germToFunctionField_functionFieldMap U) _
  rw [← hr, map_mul, map_pow, e, Scheme.ord_mul nz
    (pow_ne_zero _ ((map_ne_zero_iff _ j.functionFieldMap.hom.injective).mpr u.ne_zero)),
    unit_order i hx R, zero_add, Scheme.ord_pow, ord i u (he _ hx)]

theorem trivial_of_order (hp : 0 < p) {z : Y.functionField} (nz : z ≠ 0)
    (val : ∀ i : CodimensionOnePoint Y, Y.ord (j.functionFieldMap.hom d.a) (i : Y) =
      (p : ℤ) * Y.ord z (i : Y)) : pullback j L = 1 := by
  obtain ⟨P, rep, ord⟩ := d.orders j
  have eq : P = Scheme.principalCartierDivisor Y (Units.mk0 z nz) := by
    apply toWeilDivisor_injective
    apply Finsupp.ext
    intro i
    rw [principal_coeff]
    exact mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega) ((ord i).symm.trans (val i))
  rw [eq, toLineBundleClass_principalCartierDivisor, eq_comm, inv_eq_one] at rep
  exact rep

variable {F : Type u} [Field F] [Y.Over (Spec (.of F))]

theorem trivial_of_root (hp : 0 < p) {t : F} (nt : t ≠ 0)
    {z : Y.functionField}
    (root : z ^ p = algebraMap F Y.functionField t * j.functionFieldMap.hom d.a) :
    pullback j L = 1 := by
  have h₁ := (map_ne_zero_iff _ (algebraMap F Y.functionField).injective).mpr nt
  have h₂ := (map_ne_zero_iff _ j.functionFieldMap.hom.injective).mpr d.a.ne_zero
  have nz : z ≠ 0 := fun e ↦ (mul_ne_zero h₁ h₂) (root.symm.trans
    (by rw [e, zero_pow hp.ne']))
  apply d.trivial_of_order j hp nz
  intro i
  rw [← Scheme.ord_pow, root, Scheme.ord_mul h₁ h₂, order_constant, zero_add]

theorem root_of_trivial [IsProper (Y ↘ Spec (.of F))]
    (const : Function.Bijective (Scheme.Modules.baseRingToGlobalSections F Y))
    (triv : pullback j L = 1) :
    ∃ (z : Y.functionFieldˣ) (c : F), j.functionFieldMap.hom d.a =
      algebraMap F Y.functionField c * (z : Y.functionField) ^ p := by
  obtain ⟨P, rep, val⟩ := d.orders j
  rw [triv, inv_one] at rep
  obtain ⟨z, rfl⟩ := toLineBundleClass_eq_one_iff.mp rep
  let a := j.functionFieldMap.hom d.a / (z : Y.functionField) ^ p
  have alg : a ∈ algebraicClosure F Y.functionField := by
    apply (constant_criterion (k := F) (K := F) a).mpr
    intro i
    rw [mem_localRing_iff]
    unfold a
    rw [Scheme.ord_div _ ((map_ne_zero_iff _ j.functionFieldMap.hom.injective).mpr
      d.a.ne_zero) (pow_ne_zero _ z.ne_zero), Scheme.ord_pow, val, principal_coeff, sub_self]
  have := exact_constants const
  obtain ⟨c, e⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (mem_algebraicClosure_iff'.mp alg)
  exact ⟨z, c, (div_eq_iff (pow_ne_zero _ z.ne_zero)).mp e.symm⟩

end Datum

end Twist

end Surfaces.Eff
