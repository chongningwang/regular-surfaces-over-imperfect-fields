/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SurfaceProgram
public import Surfaces.Red.Kummer.Affine.GeometricOpen
public import Surfaces.Red.Kummer.Etale.Surface
import all Surfaces.Red.Models.Contractions.Run

/-! # Numerical criteria for bounded blowdowns -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] (A : Model k)

/-- It suffices to detect negative squares by a finite list of additive tests.
No condition on isotropic classes is needed. -/
theorem shortChains_of_tests {r : ℕ} (test : SchemeWeilDivisor A.X →ₗ[ℤ] (Fin r → ℤ))
    (detect : ∀ D, test D = 0 → 0 ≤ A.regular.pairing D D) :
    ShortChains (r + 1) A := by
  apply shortChains_of_no_family
  rintro ⟨v, neg, orth⟩
  have ind : LinearIndependent ℤ (test ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro g rel i
    let D := ∑ j, g j • v j
    have nonneg := detect D (by simpa only [D, map_sum, map_smul, Function.comp_apply] using rel)
    have diag (j) : A.regular.pairing D (v j) = g j * A.regular.pairing (v j) (v j) := by
      unfold D
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      · intro l _ ne
        rw [map_smul, LinearMap.smul_apply, orth l j ne, smul_zero]
      · simp
    have eq : A.regular.pairing D D = ∑ j, g j ^ 2 * A.regular.pairing (v j) (v j) := by
      change A.regular.pairing D (∑ j, g j • v j) = _
      simp only [map_sum, map_smul, smul_eq_mul, diag, sq, mul_assoc]
    rw [eq] at nonneg
    by_contra ne
    apply nonneg.not_gt
    exact Finset.sum_neg' (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (neg j).le)
      ⟨i, Finset.mem_univ _, mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ne) (neg i)⟩
  have := ind.fintype_card_le_finrank
  simp at this

theorem boundedBlowdowns_of_tests
    (tests : ∀ B : Model k, ∃ (r : ℕ) (t : SchemeWeilDivisor B.X →ₗ[ℤ] (Fin r → ℤ)),
      ∀ D, t D = 0 → 0 ≤ B.regular.pairing D D) :
    BoundedBlowdowns k := by
  intro B
  obtain ⟨_, t, detect⟩ := tests B
  exact ⟨_, shortChains_of_tests B t detect⟩

theorem boundedBlowdowns_of_pairing
    (fin : ∀ B : Model k, Module.Finite ℤ B.regular.pairing.range) :
    BoundedBlowdowns k :=
  fun B ↦ ⟨_, shortChains_of_pairing B (fin B)⟩

/-- A factorial chart over the ground field suffices without any scalar extension. -/
theorem shortChains_of_ground_chart {U : Scheme.{u}} [IsAffine U] [Nonempty U]
    [UniqueFactorizationMonoid Γ(U, ⊤)] (j : U ⟶ A.X) [IsOpenImmersion j] :
    ∃ n, ShortChains n A := by
  have := A.regular.proper
  have := isNoetherian_of_finiteType (A.X ↘ Spec (.of k))
  have : IsRegular A.X := ⟨A.regular.regular⟩
  have := Kummer.picard_fg_of_factorial_chart k A.regular.dimension j
  let f : SchemeWeilDivisor A.X →+ Additive (LineBundleClass A.X) :=
    { toFun := fun D ↦ Additive.ofMul (A.regular.line D)
      map_zero' := by simp
      map_add' := fun D E ↦ by rw [A.regular.line_add]; rfl }
  refine ⟨_, shortChains_of_pairing A (finite_of_kernel f.toIntLinearMap _ ?_)⟩
  intro D hd
  have eq : A.regular.line D = A.regular.line 0 := by
    rw [A.regular.line_zero]
    exact congrArg Additive.toMul (show f D = 0 from hd)
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro E
  rw [A.regular.pairing_congr eq, map_zero, LinearMap.zero_apply]

/-- A single factorial affine chart on the geometric normalization gives
a bound for this model in every characteristic. -/
theorem shortChains_of_factorial_chart {U : Scheme.{u}} [IsAffine U] [Nonempty U]
    [UniqueFactorizationMonoid Γ(U, ⊤)]
    (j : U ⟶ (A.regular.normalizedChange (AlgebraicClosure k)
      (Spec.algebraMap k (AlgebraicClosure k))).Y) [IsOpenImmersion j] :
    ∃ n, ShortChains n A :=
  ⟨_, shortChains_of_pairing A (A.regular.finite_of_geometric_squares
    (geometric_squares_of_factorial_chart A.regular j))⟩

/-- Red's Kummer injection works also in characteristics three and five.
Only degree two on the normalized geometric changes is used. -/
theorem boundedBlowdowns_of_modTwo {p : ℕ} [CharP k p] (hp : 2 < p)
    (fin : ∀ B : Model k, Finite (Kummer.modTwoH
      (B.regular.normalizedChange (AlgebraicClosure k)
        (Spec.algebraMap k (AlgebraicClosure k))).Y 2)) :
    BoundedBlowdowns k := by
  intro B
  let K := AlgebraicClosure k
  let g := Spec.algebraMap k K
  let N := B.regular.normalizedChange K g
  let f := N.π ≫ Limits.pullback.fst (B.X ↘ Spec (.of k)) g ≫ (B.X ↘ Spec (.of k))
  have := fin B
  have squares : GeometricSquares B.regular :=
    Finite.of_injective _ (Kummer.picardModTwo N.Y (Kummer.two_isUnit f hp)).injective
  exact ⟨_, shortChains_of_pairing B (B.regular.finite_of_geometric_squares squares)⟩

end Surfaces.Eff
