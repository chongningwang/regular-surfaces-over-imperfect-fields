/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Affine.GeometricChart
import TauCeti.RingTheory.OrderOfVanishing

/-! # Restricting divisor classes to the generic fiber -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.WeilDivisor

namespace Surfaces.Red.Kummer

universe u

variable {α β G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Data for deleting primes while preserving principal divisors in both directions. -/
structure Restriction (S : WeilDivisor.OrderSystem α G) (T : WeilDivisor.OrderSystem β H) where
  primes : β ↪ α
  functions : G → H
  onto : Function.Surjective functions
  orders : ∀ g b, S.ord (primes b) g = T.ord b (functions g)

namespace Restriction

variable {S : WeilDivisor.OrderSystem α G} {T : WeilDivisor.OrderSystem β H}
  (r : Restriction S T)

def divisors : WeilDivisor α →+ WeilDivisor β :=
  Finsupp.comapDomain.addMonoidHom r.primes.injective

theorem divisors_apply (D : WeilDivisor α) (b : β) : r.divisors D b = D (r.primes b) := by
  exact Finsupp.comapDomain_apply _ _ _ _

theorem principal (g : G) :
    r.divisors (S.principalDivisor g) = T.principalDivisor (r.functions g) := by
  apply Finsupp.ext
  intro b
  rw [divisors_apply]
  exact (S.coeff_principalDivisor _ _).trans
    ((r.orders g b).trans (T.coeff_principalDivisor _ _).symm)

/-- Restriction on classes, retaining the primes that meet the generic fiber. -/
def classes : S.ClassGroup →ₗ[ℤ] T.ClassGroup :=
  (OrderSystem.ClassGroup.lift S (T.divisorClass.comp r.divisors) (fun g ↦ by
    rw [AddMonoidHom.comp_apply, principal,
      OrderSystem.divisorClass_principalDivisor])).toIntLinearMap

theorem classes_apply (D : WeilDivisor α) :
    r.classes (S.divisorClass D) = T.divisorClass (r.divisors D) := by
  exact OrderSystem.ClassGroup.lift_divisorClass _ _ _ _

theorem classes_surjective : Function.Surjective r.classes := by
  intro c
  obtain ⟨D, rfl⟩ := T.divisorClass_surjective c
  refine ⟨S.divisorClass (D.embDomain r.primes), ?_⟩
  rw [classes_apply]
  exact congrArg T.divisorClass (Finsupp.comapDomain_embDomain r.primes D)

/-- Subtract a principal divisor before taking the support. -/
theorem vertical {c : S.ClassGroup} (hc : c ∈ r.classes.ker) :
    ∃ D : WeilDivisor α, S.divisorClass D = c ∧ ∀ b, D (r.primes b) = 0 := by
  obtain ⟨D, rfl⟩ := S.divisorClass_surjective c
  rw [LinearMap.mem_ker, classes_apply, OrderSystem.divisorClass_eq_zero_iff] at hc
  obtain ⟨u, hu⟩ := T.mem_principalSubgroup.mp hc
  obtain ⟨g, rfl⟩ := r.onto u
  refine ⟨D - S.principalDivisor g, by rw [map_sub, S.divisorClass_principalDivisor, sub_zero],
    fun b ↦ ?_⟩
  rw [← divisors_apply, map_sub, principal, hu, sub_self]
  rfl

/-- Only the deleted primes with nonzero divisor class can contribute to the kernel. -/
theorem kernel_finite {bad : Set α} (fin : bad.Finite)
    (good : ∀ a ∉ Set.range r.primes, a ∉ bad → S.divisorClass (Finsupp.single a 1) = 0) :
    Module.Finite ℤ r.classes.ker := by
  let cls := fun a ↦ S.divisorClass (Finsupp.single a 1)
  let P := Submodule.span ℤ (cls '' bad)
  have := Module.Finite.span_of_finite ℤ (fin.image cls)
  suffices sub : r.classes.ker ≤ P from
    Module.Finite.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)
  intro c hc
  obtain ⟨D, rfl, hz⟩ := r.vertical hc
  rw [← D.sum_single, Finsupp.sum, map_sum]
  apply P.sum_mem
  intro a ha
  have missing : a ∉ Set.range r.primes := by
    rintro ⟨b, rfl⟩
    exact (Finsupp.mem_support_iff.mp ha) (hz b)
  have mem : cls a ∈ P := by
    by_cases h : a ∈ bad
    · exact Submodule.subset_span ⟨a, h, rfl⟩
    · unfold cls
      rw [good a missing h]
      exact P.zero_mem
  have eq : Finsupp.single a (D a) = D a • (Finsupp.single a 1 : WeilDivisor α) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [eq, map_zsmul]
  exact P.smul_mem _ mem

theorem finiteDoubles_iff {bad : Set α} (fin : bad.Finite)
    (good : ∀ a ∉ Set.range r.primes, a ∉ bad → S.divisorClass (Finsupp.single a 1) = 0) :
    FiniteDoubles S.ClassGroup ↔ FiniteDoubles T.ClassGroup := by
  let e := LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr r.classes_surjective)
  rw [finiteDoubles_iff_range r.classes (r.kernel_finite fin good)]
  exact ⟨fun h ↦ h.map (f := e.toLinearMap.toAddMonoidHom) e.surjective,
    fun h ↦ h.map (f := e.symm.toLinearMap.toAddMonoidHom) e.symm.surjective⟩

end Restriction

variable {X Y : Scheme.{u}} (j : Y ⟶ X) (stalk : ∀ y, IsIso (j.stalkMap y))

include stalk in
theorem coheight_of_stalk_iso (y : Y) : Order.coheight (j y) = Order.coheight y := by
  have := stalk y
  have eq := ringKrullDim_eq_of_ringEquiv (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at eq
  exact WithBot.coe_injective eq

variable [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y] [IsDominant j]

/-- An injective dominant map inducing isomorphisms on local rings retains
precisely the prime divisors whose generic points lie in the image. -/
def stalkRestriction (stalk : ∀ y, IsIso (j.stalkMap y)) (inj : Function.Injective j) :
    Restriction (OrderSystem.ofScheme X) (OrderSystem.ofScheme Y) where
  primes := ⟨fun b ↦ ⟨j b, (coheight_of_stalk_iso j stalk b).trans b.property⟩,
    fun _ _ e ↦ Subtype.ext (inj (congrArg Subtype.val e))⟩
  functions := fun g ↦ Additive.ofMul (Units.map j.functionFieldMap.hom g.toMul)
  onto := by
    have := stalk (genericPoint Y)
    have := j.isIso_functionFieldMap
    exact (Units.mapEquiv (asIso j.functionFieldMap).commRingCatIsoToRingEquiv.toMulEquiv
      ).toAdditive.surjective
  orders := by
    intro g b
    have h := b.property
    have hx := (coheight_of_stalk_iso j stalk b).trans h
    have := stalk b
    have := krullDimLE_of_coheight_le h.le
    have := krullDimLE_of_coheight_le hx.le
    rw [OrderSystem.ofScheme_ord, OrderSystem.ofScheme_ord,
      SchemeWeilDivisor.orderAt_apply, SchemeWeilDivisor.orderAt_apply]
    change X.ord (g.toMul : X.functionField) (j b) =
      Y.ord (j.functionFieldMap.hom (g.toMul : X.functionField)) b
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one h, Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
    symm
    congr 2
    exact TauCeti.Ring.ordFrac_map_of_ringEquiv
      (asIso (j.stalkMap b)).commRingCatIsoToRingEquiv j.functionFieldMap.hom
      (j.functionFieldMap_algebraMap_stalk b) _

theorem mem_stalkRestriction (inj : Function.Injective j) (x : CodimensionOnePoint X) :
    x ∈ Set.range (stalkRestriction j stalk inj).primes ↔ (x : X) ∈ Set.range j := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩
  · rintro ⟨y, hy⟩
    have eq : Order.coheight y = 1 := by
      rw [← coheight_of_stalk_iso j stalk, hy, x.property]
    exact ⟨⟨y, eq⟩, Subtype.ext hy⟩

end Surfaces.Red.Kummer
