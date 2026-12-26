/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AbsoluteKernel
public import Surfaces.Eff.SystemSpace
public import Surfaces.Eff.WeilCoherence
public import Surfaces.Eff.FiniteDuality
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField

/-! # Uniform pole bounds for absolute derivatives on a normal projective scheme -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Surfaces.Red.Canonical KaehlerDifferential SchemeWeilDivisor

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]

private theorem derivative_stalk {U : Y.Opens} [Nonempty U] (hu : IsAffineOpen U)
    (t : CodimensionOnePoint Y) (m : (t : Y) ∈ U) (d : Derivation ℤ Y.functionField Y.functionField)
    (ok : ∀ a : Γ(Y, U), d (Y.germToFunctionField U a) ∈ localRing t) :
    ∀ z ∈ localRing t, d z ∈ localRing t := by
  let x : U := ⟨t, m⟩
  let _ := Y.presheaf.algebra_section_stalk x
  have := hu.isLocalization_stalk x
  let S := (hu.primeIdealOf x).asIdeal.primeCompl
  rintro _ ⟨z, rfl⟩
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj S z
  have unit := IsLocalization.map_units (Y.presheaf.stalk (t : Y)) (show S from b)
  let r := (Y.presheaf.germ U (t : Y) m).hom
  let j := algebraMap (Y.presheaf.stalk (t : Y)) Y.functionField
  change z * r b.val = r a at hz
  change IsUnit (r b.val) at unit
  obtain ⟨v, hv⟩ := unit.exists_right_inv
  have reg (a : Γ(Y, U)) : d (j (r a)) ∈ localRing t := by
    rw [show j (r a) = _ from Y.algebraMap_germ_eq_germToFunctionField m a]
    exact ok a
  have eq : d (j z) = j v * (d (j (r a)) - j z * d (j (r b.val))) := by
    rw [← hz, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left,
      ← mul_assoc, ← map_mul, mul_comm v, hv, map_one, one_mul]
  rw [eq]
  exact mul_mem (show j v ∈ localRing t from ⟨v, rfl⟩)
    (sub_mem (reg _) (mul_mem ⟨z, rfl⟩ (reg _)))

variable [Y.Over (Spec (.of k))]

private theorem chart_derivatives (k : Type u) [Field k] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] {ι : Type u}
    (c : Module.Basis ι Y.functionField Ω[Y.functionField⁄ℤ])
    {T : Set Y.functionField} (fin : T.Finite)
    (hc : ∀ (a : k) j, c.coord j (D ℤ _ (algebraMap k Y.functionField a)) ∈ Submodule.span k T)
    {U : Y.Opens} (hu : IsAffineOpen U) :
    ∃ B : Set Y.functionField, B.Finite ∧ ∀ t : CodimensionOnePoint Y, (t : Y) ∈ U →
      ∀ r : Y.functionField, (∀ b ∈ B, r * b ∈ localRing t) →
      ∀ j z, z ∈ localRing t → r * c.coord j (D ℤ _ z) ∈ localRing t := by
  by_cases h : Nonempty U
  · let φ : k →+* Γ(Y, U) :=
      ((Y ↘ Spec (.of k)).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
    let _ := φ.toAlgebra
    have hft : Algebra.FiniteType k Γ(Y, U) :=
      (Y ↘ Spec (.of k)).finiteType_ΓSpecIso_inv_comp_appLE hu
    have : IsScalarTower k Γ(Y, U) Y.functionField :=
      .of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE k Y U)
    obtain ⟨S, gen⟩ := hft.out
    let g := algebraMap Γ(Y, U) Y.functionField
    let B := ⋃ a ∈ (S : Set Γ(Y, U)), Set.range (c.repr (D ℤ _ (g a)))
    have fb : B.Finite := S.finite_toSet.biUnion fun _ _ ↦ Finsupp.finite_range _
    refine ⟨T ∪ B, fin.union fb, fun t m r hr j ↦ ?_⟩
    let d := r • (c.coord j).compDer (D ℤ _)
    apply derivative_stalk hu t m d
    intro a
    have ha : a ∈ Algebra.adjoin k (S : Set Γ(Y, U)) := by rw [gen]; trivial
    have reg (b : Γ(Y, U)) : g b ∈ localRing t :=
      ⟨_, Y.algebraMap_germ_eq_germToFunctionField m b⟩
    change d (g a) ∈ localRing t
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact hr _ (.inr (Set.mem_biUnion ha (Set.mem_range_self j)))
    | algebraMap a =>
      rw [show g _ = _ from (IsScalarTower.algebraMap_apply k Γ(Y, U) Y.functionField a).symm]
      change r * c.coord j (D ℤ _ (algebraMap k Y.functionField a)) ∈ localRing t
      have span : ∀ z ∈ Submodule.span k T, r * z ∈ localRing t := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz => exact hr _ (.inl hz)
        | zero => simp
        | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
        | smul a z _ ih =>
          rw [Algebra.smul_def, mul_left_comm]
          exact mul_mem (constant_mem (t : Y) a) ih
      exact span _ (hc a j)
    | add a b _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb =>
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (reg a) hb) (mul_mem (reg b) ha)
  exact ⟨∅, Set.finite_empty, fun t m ↦ (h ⟨⟨t, m⟩⟩).elim⟩

variable [IsNoetherian Y] [IsNormalScheme Y]

omit [IsNormalScheme Y] in
private theorem common_poles {T : Set Y.functionField} (fin : T.Finite) :
    ∃ E : SchemeWeilDivisor Y, ∀ b ∈ T, InSystem E b := by
  classical
  induction T, fin using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a T _ _ ih =>
    obtain ⟨E, hE⟩ := ih
    by_cases ha : a = 0
    · exact ⟨E, by simpa [ha, InSystem] using hE⟩
    let u := Additive.ofMul (Units.mk0 _ ha)
    let P : SchemeWeilDivisor Y :=
      Finsupp.ofSupportFinite (fun i ↦ orderAt i u) (finite_support_orderAt u)
    refine ⟨E ⊔ -P, fun b hb nb t ↦ ?_⟩
    rw [Finsupp.sup_apply, Finsupp.neg_apply]
    rcases hb with rfl | hb
    · have e : P t = Y.ord b (t : Y) := by
        change orderAt t u = _
        rw [orderAt_apply]; rfl
      rw [e]; omega
    · have := hE b hb nb t
      omega

variable [IsProper (Y ↘ Spec (.of k))]

include k in
/-- A single divisor bounds the poles of a family of absolute derivations
detecting every nonpower. No finiteness of the absolute p-basis is needed. -/
theorem uniform_derivatives (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ E : SchemeWeilDivisor Y, ∀ a : Y.functionField, (∀ b, a ≠ b ^ p) →
      ∃ d : Derivation ℤ Y.functionField Y.functionField, d a ≠ 0 ∧
        ∀ t : CodimensionOnePoint Y, ∀ z ∈ localRing t, d z ≠ 0 →
          0 ≤ Y.ord (d z) (t : Y) + E t := by
  classical
  have := charP_of_injective_ringHom (algebraMap k Y.functionField).injective p
  obtain ⟨J, c, T, fin, hc⟩ := bounded_constant_coordinates k Y.functionField
  have := Scheme.IsSeparated.of_isSeparated (Y ↘ Spec (.of k))
  have := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of k))
  let A := FiniteDuality.affineCover Y
  choose B fb hb using fun i ↦ chart_derivatives k c fin hc (A.aff i)
  obtain ⟨E, hE⟩ := common_poles (Y := Y) (Set.finite_iUnion fb)
  refine ⟨E, fun a ha ↦ ?_⟩
  have nz : D ℤ Y.functionField a ≠ 0 := by
    rw [ne_eq, absolute_D_eq_zero_iff p]
    exact fun ⟨b, e⟩ ↦ ha b e.symm
  obtain ⟨j, hj⟩ := not_forall.mp (mt c.forall_coord_eq_zero_iff.mp nz)
  let d := (c.coord j).compDer (D ℤ Y.functionField)
  refine ⟨d, hj, fun t z hz nd ↦ ?_⟩
  have : IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show (t : Y) ∈ ⨆ i, A.U i by rw [A.covers]; trivial)
  obtain ⟨u, hu⟩ := exists_orderAt_eq t (E t)
  let r : Y.functionField := u.toMul
  have nr : r ≠ 0 := u.toMul.ne_zero
  have eq : Y.ord r (t : Y) = E t := by rw [orderAt_apply] at hu; exact hu
  have ok (b) (h : b ∈ B i) : r * b ∈ localRing t := by
    by_cases nb : b = 0
    · simp [nb]
    rw [mem_localRing_iff, Scheme.ord_mul nr nb, eq, add_comm]
    exact hE b (Set.mem_iUnion.mpr ⟨i, h⟩) nb t
  have v : r * d z ∈ localRing t := hb i t hi r ok j z hz
  rw [mem_localRing_iff, Scheme.ord_mul nr nd, eq, add_comm] at v
  exact v

end Surfaces.Eff
