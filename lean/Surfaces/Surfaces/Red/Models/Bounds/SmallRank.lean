/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Descent
public import Surfaces.Red.RegularCase
public import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn

/-! # Geometric integrality for imperfection degree at most one -/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry IntermediateField Polynomial
open scoped TensorProduct

namespace Surfaces.Red

universe u

variable {k K E Ω : Type u} [Field k] [Field K] [Field E] [Field Ω]
  [Algebra k K] [Algebra k E] {p : ℕ}

/-- The power basis argument in TauCeti's minimal polynomial comparison also
works for simple inseparable extensions. -/
theorem disjoint_simple [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω]
    (hex : IsIntegrallyClosedIn k E) (F : IntermediateField k Ω) (b : PowerBasis k F) :
    F.LinearDisjoint E := by
  let z : Ω := b.gen
  have hz : IsIntegral k z := b.isIntegral_gen.map F.val
  have deg : (minpoly E z).natDegree = b.dim := by
    rw [← TauCeti.minpoly.map_algebraMap_of_isIntegrallyClosedIn hex hz,
      natDegree_map_eq_of_injective (algebraMap k E).injective,
      ← IntermediateField.minpoly_eq, b.natDegree_minpoly]
  let B := b.basis.reindex (finCongr deg.symm)
  have powers : F.val ∘ B = fun i : Fin (minpoly E z).natDegree ↦ z ^ (i : ℕ) := by
    ext i
    simp only [Function.comp_apply, B, Module.Basis.reindex_apply, PowerBasis.coe_basis,
      finCongr_symm_apply, Fin.val_cast, IntermediateField.coe_val, IntermediateField.coe_pow, z]
  exact .of_basis_left B (powers ▸ linearIndependent_pow z)

theorem small_tensor [ExpChar k p] [FiniteDimensional k K] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap k K)) (dim : Module.finrank k K ≤ p)
    (hex : IsIntegrallyClosedIn k E) : IsDomain (K ⊗[k] E) := by
  obtain ⟨x, _, gen⟩ := Canonical.generators hp ht (show Module.finrank k K ≤ p ^ 1 by
    simpa using dim) (Set.univ_nonempty) (by simp)
  have single : Set.range x = {x 0} := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      rw [Subsingleton.elim i 0]
      rfl
    · rintro rfl
      exact ⟨0, rfl⟩
  rw [single] at gen
  let b := (adjoin.powerBasis (Algebra.IsIntegral.isIntegral (x 0))).map
    ((IntermediateField.equivOfEq gen).trans IntermediateField.topEquiv)
  let e : K →ₐ[k] AlgebraicClosure E := IsAlgClosed.lift
  have := (disjoint_simple hex e.fieldRange (b.map e.equivFieldRange)).isDomain
  exact MulEquiv.isDomain _ (Algebra.TensorProduct.congr e.equivFieldRange
    (AlgEquiv.refl : E ≃ₐ[k] E)).toMulEquiv

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Any finite obstruction must involve at least two independent p-roots. -/
theorem obstruction_degree [ExpChar k p] [FiniteDimensional k K] (hp : 1 < p)
    (h : RegularSurface k X) (ht : Frobenius.HeightOne p (algebraMap k K))
    (bad : let _ := h.integral; ¬ _root_.IsReduced (K ⊗[k] X.functionField)) :
    p ^ 2 ≤ Module.finrank k K := by
  have := h.integral
  have := h.regularScheme
  have gt : p < Module.finrank k K := by
    by_contra! dim
    have := small_tensor hp ht dim (exact_constants h.constants)
    exact bad inferInstance
  have := Canonical.inseparable ht
  obtain ⟨n, dim⟩ := IsPurelyInseparable.finrank_eq_pow k K p
  rw [dim] at gt ⊢
  apply Nat.pow_le_pow_right (by omega)
  by_contra! hn
  interval_cases n <;> simp at gt
  omega

theorem integral_small_extension [ExpChar k p] [FiniteDimensional k K]
    (hp : 1 < p) (h : RegularSurface k X) (ht : Frobenius.HeightOne p (algebraMap k K))
    (roots : ∀ c : k, ∃ z : K, z ^ p = algebraMap k K c) (dim : Module.finrank k K ≤ p) :
    GeometricallyIntegral (X ↘ Spec (.of k)) := by
  have := h.integral
  have := h.regularScheme
  have := small_tensor hp ht dim (exact_constants h.constants)
  apply h.integral_iff_reduced.mpr
  rw [geometricallyReduced_iff_functionField, Algebra.isGeometricallyReduced_field_iff]
  exact Frobenius.reduced_extension hp roots inferInstance _

/-- Degree of the extension defined by a particular ring homomorphism.
The module structure here is scalar restriction along the given map. -/
@[expose] def DegreeLE (f : k →+* K) (n : ℕ) : Prop :=
  letI := f.toAlgebra
  FiniteDimensional k K ∧ Module.finrank k K ≤ n

/-- If [k : k^p] ≤ p, even the nefness and characteristic bounds are unnecessary. -/
theorem integral_small_rank [ExpChar k p] (hp : 1 < p)
    (dim : DegreeLE (frobenius k p) p) (h : RegularSurface k X) :
    GeometricallyIntegral (X ↘ Spec (.of k)) := by
  let _ : Algebra k k := (frobenius k p).toAlgebra
  have := dim.1
  exact integral_small_extension hp h (K := k) (fun z ↦ ⟨z, rfl⟩) (fun c ↦ ⟨c, rfl⟩) dim.2

theorem regularCase_small_rank [CharP k p] [ExpChar k p] (dim : DegreeLE (frobenius k p) p) :
    RegularCase k X p := by
  apply regularCase_of_branches k X p RegularSurface.irreducible
  · exact fun hp h _ _ _ ↦ h.integral_iff_reduced.mp (integral_small_rank (by omega) dim h)
  exact fun hp h _ _ _ _ ↦ h.integral_iff_reduced.mp (integral_small_rank (by omega) dim h)

end Surfaces.Red
