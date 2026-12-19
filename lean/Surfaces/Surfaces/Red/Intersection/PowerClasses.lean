/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.DetectDegree
public import Surfaces.Red.Intersection.GeometricCurve
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Multiplicity

/-! # Finiteness from geometric line bundles modulo powers -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red

universe u v w

/-- A finite set of representatives modulo nth powers controls every
integer-valued homomorphism, by repeated divisibility in ℤ. -/
theorem dual_finite_of_powers {G : Type v} [CommGroup G] {n : ℕ} (hn : 1 < n)
    (reps : ∃ S : Set G, S.Finite ∧ ∀ x : G, ∃ a ∈ S, ∃ y, x = a * y ^ n) :
    Module.Finite ℤ (Additive G →ₗ[ℤ] ℤ) := by
  obtain ⟨S, fin, rep⟩ := reps
  have := fin.to_subtype
  let E : (Additive G →ₗ[ℤ] ℤ) →ₗ[ℤ] S → ℤ :=
    LinearMap.pi fun s ↦ LinearMap.applyₗ (Additive.ofMul s.val)
  apply Module.Finite.of_injective E
  rw [injective_iff_map_eq_zero]
  intro f zero
  have div (m : ℕ) (x : G) : (n : ℤ) ^ m ∣ f (Additive.ofMul x) := by
    induction m generalizing x with
    | zero => simp
    | succ m ih =>
      obtain ⟨a, ha, y, rfl⟩ := rep x
      have eq : f (Additive.ofMul a) = 0 := congrFun zero ⟨a, ha⟩
      change _ ∣ f (Additive.ofMul a + n • Additive.ofMul y)
      rw [map_add, eq, zero_add, map_nsmul, nsmul_eq_mul, pow_succ']
      exact mul_dvd_mul_left _ (ih y)
  apply LinearMap.ext
  intro x
  change f x = 0
  by_contra ne
  have finite : FiniteMultiplicity (n : ℤ) (f x) :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa using hn.ne', ne⟩
  exact finite.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) (div _ x.toMul)

/-- If a linear map into a finite module detects all nonzero values
of another map, the latter has finitely generated image. -/
theorem finite_of_kernel {R : Type*} [CommRing R] [IsNoetherianRing R]
    {D : Type u} {A : Type v} {B : Type w}
    [AddCommGroup D] [Module R D] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Module.Finite R A]
    (f : D →ₗ[R] A) (g : D →ₗ[R] B) (ker : f.ker ≤ g.ker) :
    Module.Finite R g.range := by
  have sub : f.rangeRestrict.ker ≤ g.rangeRestrict.ker := by
    intro x hx
    exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp
      (ker (LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hx))))))
  apply Module.Finite.of_surjective
    (LinearMap.liftOfSurjective f.surjective_rangeRestrict ⟨g.rangeRestrict, sub⟩)
  intro x
  obtain ⟨y, rfl⟩ := g.surjective_rangeRestrict x
  exact ⟨_, LinearMap.equivOfSurjective_apply _ sub⟩

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) (K : Type u) [Field K] [Algebra k K] [Algebra.IsIntegral k K]

variable {Z : Scheme.{u}} (π : Z ⟶ scalarExtension k X K) [IsFinite π] [Surjective π]

/-- Each prime of X has an integer-valued degree test on geometric
line bundles detecting its nonzero intersections downstairs. -/
theorem RegularSurface.geometric_test (i : CodimensionOnePoint X) :
    ∃ φ : Additive (LineBundleClass Z) →ₗ[ℤ] ℤ, ∀ D,
      φ (Additive.ofMul (pullback (π ≫ scalarProjection k X K) (h.line D))) = 0 →
        h.pairing D (Finsupp.single i 1) = 0 := by
  let _ := curveOver k i
  have := h.prime_curve i
  obtain ⟨T, over, curve, g, aff, t, dom, eq⟩ := h.geometric_curve K π i
  let j := (prime i).subschemeι
  have tdim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := T) K
  have : RelativeDimensionLE 1 (T ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr tdim.le
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    K (X := T) tdim.le
  let φ : Additive (LineBundleClass Z) →+ ℤ :=
    { toFun := fun a ↦ intersectionNumber K t a.toMul
      map_zero' := intersectionNumber_one K t
      map_add' := fun _ _ ↦ intersectionNumber_mul_of_isIntegral K t _ _ }
  refine ⟨φ.toIntLinearMap, fun D zero ↦ ?_⟩
  change intersectionNumber K t (pullback (π ≫ scalarProjection k X K) (h.line D)) = 0 at zero
  rw [intersectionNumber_pullback, eq] at zero
  rw [h.pairing_comm, h.pairing_eq_degree]
  obtain ⟨A, amp⟩ := h.ample
  have cdim := h.curveDim i
  have : RelativeDimensionLE 1 ((prime i).subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr cdim.le
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    k (X := (prime i).subscheme) cdim.le
  rcases lt_trichotomy 0 (intersectionNumber k j (h.line D)) with pos | e | neg
  · exact False.elim ((Curve.positive_over j g dom amp pos (K := K)).ne' zero)
  · exact e.symm
  · have pos : 0 < intersectionNumber k j (h.line D)⁻¹ := by
      rw [intersectionNumber_inv_of_isIntegral]
      exact neg_pos.mpr neg
    have lt := Curve.positive_over j g dom amp pos (K := K)
    rw [intersectionNumber_inv_of_isIntegral, zero, neg_zero] at lt
    exact (lt_irrefl _ lt).elim

include π in
/-- A finite Picard quotient on any finite surjective cover of the
geometric surface suffices, including the normalization of its reduction. -/
theorem RegularSurface.finite_of_power_classes {n : ℕ} (hn : 1 < n)
    (reps : ∃ S : Set (LineBundleClass Z), S.Finite ∧
      ∀ x, ∃ a ∈ S, ∃ y, x = a * y ^ n) :
    Module.Finite ℤ h.pairing.range := by
  let G := Additive (LineBundleClass Z)
  have : Module.Finite ℤ (G →ₗ[ℤ] ℤ) := dual_finite_of_powers hn reps
  let F : SchemeWeilDivisor X →+ G :=
    { toFun := fun D ↦ Additive.ofMul (pullback (π ≫ scalarProjection k X K) (h.line D))
      map_zero' := by rw [h.line_zero, pullback_one]; rfl
      map_add' := fun D E ↦ by rw [h.line_add, pullback_mul]; rfl }
  let E : G →ₗ[ℤ] (G →ₗ[ℤ] ℤ) →ₗ[ℤ] ℤ := LinearMap.applyₗ
  apply finite_of_kernel (E.comp F.toIntLinearMap)
  intro D hd
  apply LinearMap.mem_ker.mpr
  ext i
  obtain ⟨φ, test⟩ := h.geometric_test K π i
  exact test D (DFunLike.congr_fun (LinearMap.mem_ker.mp hd) φ)

end Surfaces.Red
