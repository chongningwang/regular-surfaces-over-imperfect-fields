/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Numerical
public import Surfaces.Red.Intersection.PrimeSupport
public import Surfaces.Red.Models.Resolution.Cartier

/-! # Finite generation under modifications and finite homeomorphisms -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass AlgebraicGeometry.Scheme.IdealSheafData

namespace Surfaces.Red.RegularSurface

universe u

variable {k l : Type u} [Field k] [Field l] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of l))]
  (h : RegularSurface k X) (r : RegularSurface l Y)

/-- If only one prime in the support of a divisor can have nonzero degree,
vanishing against the divisor forces that degree to vanish as well. -/
theorem detect_prime (D L : SchemeWeilDivisor X) (i : CodimensionOnePoint X)
    (nz : L i ≠ 0) (zero : h.pairing D L = 0)
    (others : ∀ j, L j ≠ 0 → j ≠ i → h.pairing D (Finsupp.single j 1) = 0) :
    h.pairing D (Finsupp.single i 1) = 0 := by
  classical
  have eq (j : CodimensionOnePoint X) :
      h.pairing D (Finsupp.single j (L j)) = L j * h.pairing D (Finsupp.single j 1) := by
    rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have sum : h.pairing D (L.sum Finsupp.single) = 0 := by rw [Finsupp.sum_single, zero]
  rw [Finsupp.sum, map_sum, Finset.sum_eq_single i] at sum
  · rw [eq] at sum
    exact (mul_eq_zero.mp sum).resolve_left nz
  · intro j hj ne
    rw [eq, others j (Finsupp.mem_support_iff.mp hj) ne, mul_zero]
  · exact fun out ↦ (out (Finsupp.mem_support_iff.mpr nz)).elim

/-- Suppose the primes away from a finite set have distinct prime images.
The numerical group upstairs embeds in the dual of the numerical group
downstairs together with one copy of ℤ for each omitted prime. -/
theorem finite_of_prime_images (f : Y ⟶ X) [IsProper f] [IsDominant f]
    (S : Set (CodimensionOnePoint Y)) (fin : S.Finite)
    (image : ∀ i ∉ S, Order.coheight (f (i : Y)) = 1)
    (inj : Set.InjOn (fun i : CodimensionOnePoint Y ↦ f (i : Y)) Sᶜ)
    (fg : Module.Finite ℤ h.pairing.range) : Module.Finite ℤ r.pairing.range := by
  obtain ⟨T, ht⟩ := h.numerical_pullback r f
  apply r.finite_of_tests T S fin
  intro D zero exception
  ext i
  change r.pairing D (Finsupp.single i 1) = 0
  by_cases hi : i ∈ S
  · exact exception i hi
  let g : {j // j ∉ S} → CodimensionOnePoint X := fun j ↦ ⟨f j.val, image j.val j.property⟩
  let t := g ⟨i, hi⟩
  obtain ⟨L, rep, supp⟩ := h.prime_transform r f t
  have mem : L i ≠ 0 := (supp i).mpr ((prime_contains t t).mpr rfl)
  apply r.detect_prime D L i mem
  · have z := zero (h.pairing.rangeRestrict (Finsupp.single t 1))
    rw [ht _ L rep] at z
    rw [r.pairing_comm]
    exact z
  intro j hj ne
  by_cases out : j ∈ S
  · exact exception j out
  have eq : g ⟨j, out⟩ = t := (prime_contains (g ⟨j, out⟩) t).mp ((supp j).mp hj)
  exact (ne (inj out hi (congrArg Subtype.val eq))).elim

open Modification

variable {Z : Scheme.{u}}

/-- Finite generation passes from the original regular surface to any
regular projective resolution of a finite homeomorphic cover. -/
theorem finite_resolution [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    (π : Z ⟶ X) [IsFinite π] [IsDominant π] (homeo : IsHomeomorph π)
    (σ : Y ⟶ Z) [IsModification σ] (fg : Module.Finite ℤ h.pairing.range) :
    Module.Finite ℤ r.pairing.range := by
  have := h.proper
  have := r.integral
  let S := {i : CodimensionOnePoint Y | IsClosed {σ (i : Y)}}
  have over (i : CodimensionOnePoint Y) (hi : i ∉ S) : Order.coheight (σ (i : Y)) = 1 := by
    have mem : i ∈ Set.range (strictPrime σ) := by
      by_contra out
      exact hi (closed_of_not_strict σ (π ≫ X ↘ Spec (.of k)) r.dimension i out)
    obtain ⟨j, rfl⟩ := mem
    rw [strictPrime_image]
    exact j.property
  apply h.finite_of_prime_images r (σ ≫ π) S (finite_exceptional r σ) _ _ fg
  · intro i hi
    let e : Z ≃o X :=
      { Equiv.ofBijective π homeo.bijective with
        map_rel_iff' := by
          intro x y
          change π x ≤ π y ↔ x ≤ y
          rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
          exact homeo.isEmbedding.isInducing.specializes_iff }
    exact (Order.coheight_orderIso e (σ i)).trans (over i hi)
  · intro i hi j _ eq
    let t : CodimensionOnePoint Z := ⟨_, over i hi⟩
    exact (unique_prime σ t).unique rfl (homeo.bijective.1 eq).symm

end Surfaces.Red.RegularSurface
