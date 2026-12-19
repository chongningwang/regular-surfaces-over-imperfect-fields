/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CyclicDual
public import Surfaces.Eff.TwistScheme

/-! # The weight-zero functional on the twisted cover

The rational projection preserves all codimension-one local rings. It
gives a generator for the relative dual at every prime.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Canonical

namespace CyclicCover

variable {S : Scheme.{u}} [IsIntegral S] {p : ℕ} {b : S.functionField} (c : CyclicCover p b)

/-- The same rational projection is integral and perfect in every chart. -/
@[expose] def Graded [IsNoetherian c.Y] : Prop :=
  let _ := c.f.functionFieldMap.hom.toAlgebra
  ∃ π : c.Y.functionField →ₗ[S.functionField] S.functionField,
    Twist.Projection S.functionField p c.root π ∧
    ∀ i : CodimensionOnePoint c.Y, Twist.LocalProjection (localRing i) c.root π

theorem Graded.duality [IsNoetherian c.Y] [IsNormalScheme c.Y] (h : c.Graded) :
    let _ := c.f.functionFieldMap.hom.toAlgebra
    let _ : ∀ i : CodimensionOnePoint c.Y, IsDiscreteValuationRing (c.Y.presheaf.stalk (i : c.Y)) :=
      fun i ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
    FiniteDuality S.functionField (0 : SchemeWeilDivisor c.Y) := by
  intro _ _
  obtain ⟨π, proj, reg⟩ := h
  have := c.basis.finite
  obtain ⟨τ, act, eq⟩ := proj.dual
  refine ⟨τ, act, fun i ↦ ⟨1, one_ne_zero, ?_, fun φ ↦ ?_⟩⟩
  · rw [Scheme.ord_one]; rfl
  rw [one_mul]
  exact (reg i).self_dual proj (eq φ)

end CyclicCover

namespace Twist

variable {k : Type u} [Field k] {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S]
  [X.Over (Spec (.of k))] [S.Over (Spec (.of (RatFunc k)))]
  {p : ℕ} [Fact p.Prime] [CharP k p] {L : LineBundleClass X} {d : Datum p L} {g : S ⟶ X}
  [IsDominant g] (c : CyclicCover p (coefficient k d g))

theorem graded [IsNoetherian c.Y] (h : RegularVariety k X)
    (q : IsPullback g (S ↘ Spec (.of (RatFunc k))) (X ↘ Spec (.of k))
      (Spec.algebraMap k (RatFunc k))) : c.Graded := by
  let _ := c.f.functionFieldMap.hom.toAlgebra
  have hp := (Fact.out : p.Prime).one_lt
  have := (variety q h).regular
  have := charP_of_injective_ringHom (algebraMap k (RatFunc k)).injective p
  have ht := height_generic c.f (c.height (RatFunc k))
  have nz : c.root ≠ 0 := by
    intro e
    have z := c.root_pow
    rw [e, zero_pow (by omega : p ≠ 0)] at z
    exact ((map_ne_zero_iff _ c.f.functionFieldMap.hom.injective).mpr
      (coefficient_ne_zero d g)) z.symm
  obtain ⟨π, proj⟩ := projection c.basis c.dim nz c.root_pow (by omega)
  refine ⟨π, proj, fun i ↦ ?_⟩
  obtain ⟨V, aff, hx, v, a, nv, eq, -, gen⟩ := local_chart c h (by omega) i q
  have : Nonempty V := ⟨⟨_, hx⟩⟩
  let w := c.root / c.f.functionFieldMap.hom v
  let U := c.f ⁻¹ᵁ V
  have hy : (i : c.Y) ∈ U := hx
  let _ := ((algebraMap S.functionField c.Y.functionField).comp
    (algebraMap Γ(S, V) S.functionField)).toAlgebra
  have : IsScalarTower Γ(S, V) S.functionField c.Y.functionField := .of_algebraMap_eq' rfl
  have base : ∃ b : Γ(S, V), algebraMap Γ(S, V) c.Y.functionField b = w ^ p :=
    ⟨a.val, eq.symm⟩
  refine ⟨integral_on_chart (by omega) ht π i (aff.preimage c.f) hx ?_, v, nv, ?_⟩
  · have hπ : IntegralDual (c.Y.germToFunctionField U).hom.range π := by
      rw [show (c.Y.germToFunctionField U).hom.range =
        (Algebra.adjoin Γ(S, V) {w}).toSubring from gen]
      exact proj.chart hp v base
    intro r
    obtain ⟨s, e⟩ := hπ _ ⟨r, rfl⟩
    exact ⟨_, (c.Y.algebraMap_germ_eq_germToFunctionField hy s).trans e⟩
  · let a' := Units.map (c.f.app V).hom.toMonoidHom a
    have e : w ^ p = c.Y.germToFunctionField U a'.val :=
      eq.trans (ConcreteCategory.congr_hom (c.f.germToFunctionField_functionFieldMap V) a.val)
    have val := unit_order i hy a'
    rw [← e, Scheme.ord_pow] at val
    have z := (mul_eq_zero.mp val).resolve_left (show (p : ℤ) ≠ 0 by omega)
    change w ∈ localRing i ∧ w⁻¹ ∈ localRing i
    rw [mem_localRing_iff, mem_localRing_iff, Scheme.ord_inv, z, neg_zero]
    exact ⟨le_rfl, le_rfl⟩

end Twist

end Surfaces.Eff
