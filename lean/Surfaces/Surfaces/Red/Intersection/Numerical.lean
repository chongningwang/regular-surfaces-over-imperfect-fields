/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Resolution
public import Surfaces.Red.Intersection.Sections
public import Surfaces.Red.Models.Resolution.Exceptional
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Numerical classes and proper pullback -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass AlgebraicGeometry.Scheme.IdealSheafData

namespace Surfaces.Red.RegularSurface

universe u

variable {k l : Type u} [Field k] [Field l] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of l))]
  (h : RegularSurface k X) (r : RegularSurface l Y)

include h in
/-- An integral closed curve on a regular surface is the reduced closure
of a codimension-one point. -/
theorem curve_prime {C : Scheme.{u}} [IsIntegral C] (j : C ⟶ X) [IsClosedImmersion j]
    (dim : topologicalKrullDim C = 1) :
    ∃ (i : CodimensionOnePoint X) (e : C ⟶ (prime i).subscheme), IsIso e ∧
      e ≫ (prime i).subschemeι = j := by
  have := h.proper
  have := h.integral
  let x := j (genericPoint C)
  have cl : Set.range j = closure {x} := by
    refine Set.Subset.antisymm ?_ (closure_minimal (Set.singleton_subset_iff.mpr
      ⟨genericPoint C, rfl⟩) j.isClosedMap.isClosed_range)
    rintro _ ⟨y, rfl⟩
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes y).map j.continuous)
  have ht : Order.height x = 1 := by
    rw [← topologicalKrullDim_range_of_isPreimmersion j, cl,
      ← TauCeti.height_eq_topologicalKrullDim_closure_singleton] at dim
    exact WithBot.coe_eq_coe.mp dim
  have hc := coheight_add_height_eq_topologicalKrullDim k x
  rw [ht, h.dimension] at hc
  have co : Order.coheight x = 1 := by
    have eq : Order.coheight x + 1 = 2 := WithBot.coe_eq_coe.mp hc
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp (eq.le.trans (by norm_num))
      |>.antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (eq.ge.trans' (by norm_num)))
  let i : CodimensionOnePoint X := ⟨x, co⟩
  let I := prime i
  have ker : I.subschemeι.ker ≤ j.ker := by
    rw [ker_subschemeι]
    exact vanishingIdeal_le_ker_of_range_subset j cl.le
  let e := IsClosedImmersion.lift I.subschemeι j ker
  have fac : e ≫ I.subschemeι = j := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (e ≫ I.subschemeι) := by rw [fac]; infer_instance
  have := IsClosedImmersion.of_comp_isClosedImmersion e I.subschemeι
  have : Surjective e := by
    constructor
    intro y
    have mem : I.subschemeι y ∈ Set.range j := by
      rw [cl]
      have eq : (I.support : Set X) = closure {x} := coe_support_vanishingIdeal _
      rw [← eq, ← I.range_subschemeι]
      exact ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := mem
    exact ⟨z, I.subschemeι.isClosedEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, fac, hz])⟩
  exact ⟨i, e, isIso_of_isClosedImmersion_of_surjective e, fac⟩

theorem test_of_pairing_zero (D : SchemeWeilDivisor X) (ω : InvertibleSheaf X)
    (rep : h.line D = LineBundleClass.mk ω) (zero : h.pairing D = 0) :
    TestDegrees k X ω (· = 0) := by
  rw [testDegrees_iff_intersection]
  intro C int over j closed comm dim
  obtain ⟨i, e, iso, fac⟩ := h.curve_prime j dim
  let _ := curveOver k i
  have base : e ≫ (prime i).subscheme ↘ Spec (.of k) = C ↘ Spec (.of k) := by
    rw [comm, ← fac, Category.assoc]
    rfl
  change intersectionNumber k j (LineBundleClass.mk ω) = 0
  rw [← rep, ← fac, intersectionNumber_def, ← pullback_comp,
    eulerDegree_pullback_of_isIso e base, ← intersectionNumber_def, ← h.pairing_eq_degree,
    h.pairing_comm, zero, LinearMap.zero_apply]

/-- Pullback acts on integral numerical classes, even when the exact
fields of constants of the surfaces are different. -/
theorem numerical_pullback (f : Y ⟶ X) [IsProper f] :
    ∃ T : h.pairing.range →ₗ[ℤ] r.pairing.range, ∀ D E,
      r.line E = pullback f (h.line D) →
      T (h.pairing.rangeRestrict D) = r.pairing.rangeRestrict E := by
  choose L rep using fun D ↦ r.line_surjective (pullback f (h.line D))
  let F : SchemeWeilDivisor X →+ r.pairing.range :=
    { toFun := fun D ↦ r.pairing.rangeRestrict (L D)
      map_zero' := by
        have eq : r.line (L 0) = r.line 0 := by rw [rep, line_zero, line_zero, pullback_one]
        rw [← map_zero r.pairing.rangeRestrict]
        exact Subtype.ext (LinearMap.ext (r.pairing_congr eq))
      map_add' := fun D E ↦ by
        have eq : r.line (L (D + E)) = r.line (L D + L E) := by
          rw [rep, h.line_add, pullback_mul, r.line_add, rep, rep]
        rw [← map_add]
        exact Subtype.ext (LinearMap.ext (r.pairing_congr eq)) }
  have ker : h.pairing.rangeRestrict.ker ≤ F.toIntLinearMap.ker := by
    intro D hd
    have zero : h.pairing D = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hd)
    obtain ⟨ω, hw⟩ := mk_surjective (h.line D)
    have test := h.test_of_pairing_zero D ω hw.symm zero
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change r.pairing (L D) = 0
    ext i
    let _ := curveOver l i
    change r.pairing (L D) (Finsupp.single i 1) = 0
    rw [r.pairing_comm, r.pairing_eq_degree, rep, ← hw]
    exact h.degree_zero r f test i
  refine ⟨LinearMap.liftOfSurjective h.pairing.surjective_rangeRestrict
    ⟨F.toIntLinearMap, ker⟩, fun D E he ↦ ?_⟩
  rw [LinearMap.equivOfSurjective_apply]
  exact Subtype.ext (LinearMap.ext (r.pairing_congr ((rep D).trans he.symm)))

/-- Evaluations against a family of classes. Symmetry of the intersection
form ensures that this depends only on the numerical class of the divisor. -/
theorem numerical_evaluation {A : Type u} [AddCommGroup A] [Module ℤ A]
    (T : A →ₗ[ℤ] h.pairing.range) :
    ∃ E : h.pairing.range →ₗ[ℤ] A →ₗ[ℤ] ℤ, ∀ D a,
      E (h.pairing.rangeRestrict D) a = (T a).val D := by
  let F := (h.pairing.range.subtype.comp T).flip
  have ker : h.pairing.rangeRestrict.ker ≤ F.ker := by
    intro D hd
    have zero : h.pairing D = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hd)
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro a
    obtain ⟨C, eq⟩ := (T a).property
    change (T a).val D = 0
    rw [← eq, h.pairing_comm, zero, LinearMap.zero_apply]
  refine ⟨LinearMap.liftOfSurjective h.pairing.surjective_rangeRestrict
    ⟨F, ker⟩, fun D a ↦ ?_⟩
  rw [LinearMap.equivOfSurjective_apply]
  rfl

/-- Finitely many tests suffice even if each prime is recovered only
up to multiplication by a nonzero integer. -/
theorem finite_of_tests {A : Type u} [AddCommGroup A] [Module ℤ A] [Module.Finite ℤ A]
    (T : A →ₗ[ℤ] h.pairing.range) (S : Set (CodimensionOnePoint X)) (fin : S.Finite)
    (test : ∀ D, (∀ a, (T a).val D = 0) → (∀ i ∈ S, h.pairing D (Finsupp.single i 1) = 0) →
      h.pairing D = 0) : Module.Finite ℤ h.pairing.range := by
  have := fin.to_subtype
  obtain ⟨E, eq⟩ := h.numerical_evaluation T
  let G : h.pairing.range →ₗ[ℤ] S → ℤ :=
    LinearMap.pi fun i ↦ (LinearMap.applyₗ (R := ℤ) (M₂ := ℤ)
      (Finsupp.single i.val 1)).comp h.pairing.range.subtype
  apply Module.Finite.of_injective (E.prod G)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨D, rfl⟩ := h.pairing.surjective_rangeRestrict x
  have left : E (h.pairing.rangeRestrict D) = 0 := congrArg Prod.fst hx
  have right : G (h.pairing.rangeRestrict D) = 0 := congrArg Prod.snd hx
  apply Subtype.ext
  apply test D
  · intro a
    rw [← eq, left, LinearMap.zero_apply]
  · exact fun i hi ↦ congrFun right ⟨i, hi⟩

end Surfaces.Red.RegularSurface
