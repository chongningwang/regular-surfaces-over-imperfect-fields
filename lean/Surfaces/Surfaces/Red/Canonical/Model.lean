/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Comparison
public import Surfaces.Red.Canonical.Scalars

/-! # The global canonical formula over the finite witness field -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Surfaces.Red.Canonical

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] {p : ℕ} [ExpChar k p]

/-- The divisor appearing in the relation has top-degree duality over K. -/
theorem canonical_model (h : RegularSurface k X) {ω : InvertibleSheaf X}
    (can : IsCanonical k X ω) (hp : 1 < p)
    (base : Frobenius.HeightOne p (algebraMap k K))
    (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k)))
    (bad : let _ := h.integral; ¬ _root_.IsReduced (K ⊗[k] X.functionField)) :
    let _ := N.integral
    let _ := N.proper
    let _ := isNoetherian_of_finiteType
      (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K))
    let _ : N.Y.Over (Spec (.of K)) :=
      ⟨N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K)⟩
    let _ : ∀ t : CodimensionOnePoint N.Y,
        IsDiscreteValuationRing (N.Y.presheaf.stalk (t : N.Y)) :=
      let _ := N.normal
      fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
    let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
    (∀ B : SchemeWeilDivisor N.Y, ∃! C : Scheme.CartierDivisor N.Y,
      C.toWeilDivisor = p • B) ∧
    ∃ (D M F : SchemeWeilDivisor N.Y) (Q : Scheme.CartierDivisor N.Y),
      TopDual K N.Y D.sheaf ∧ Movable M ∧ M ≠ 0 ∧ Fixed (M + F) F ∧
      Q.toWeilDivisor = D + (p - 1) • (M + F) ∧
      Q.toLineBundleClass = LineBundleClass.pullback f (LineBundleClass.mk ω) := by
  intro integral proper noeth over dvr f
  have := N.normal
  have := N.finite
  have := h.integral
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : IsFinite (Spec.algebraMap k K) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let _ : N.Y.Over (Spec (.of k)) := ⟨f ≫ (X ↘ Spec (.of k))⟩
  have : f.IsOver (Spec (.of k)) := ⟨rfl⟩
  have comp : (N.Y ↘ Spec (.of K)) ≫ Spec.algebraMap k K = N.Y ↘ Spec (.of k) := by
    change (N.π ≫ pullback.snd _ _) ≫ _ = f ≫ _
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  obtain ⟨dom, height⟩ := Frobenius.extension_height h base N
  obtain ⟨cart, D, P, Q, M, F, dual, rep, mov, ne, fixed, eq, pull⟩ :=
    corrected_model h ω hp base N bad
  exact ⟨cart, D + P.toWeilDivisor, M, F, Q,
    (canonical_divisor f (by omega : 0 < p) height can D P rep dual).over comp,
    mov, ne, fixed, eq, pull⟩

open WeilDivisor SchemeWeilDivisor

/-- On a proper normal integral scheme the zero divisor cannot occur in
the complete linear system of a nonzero effective divisor. -/
theorem nonzero_member (l : Type u) [Field l] {Y : Scheme.{u}} [Y.Over (Spec (.of l))]
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [IsProper (Y ↘ Spec (.of l))]
    {M A : SchemeWeilDivisor Y} (pos : 0 ≤ M) (ne : M ≠ 0)
    (mem : A ∈ (orders Y).completeLinearSystem M) : A ≠ 0 := by
  rintro rfl
  obtain ⟨g, hg⟩ := (orders Y).linearlyEquivalent_iff_exists_principalDivisor.mp
    ((orders Y).mem_completeLinearSystem.mp mem).2
  rw [sub_zero] at hg
  let z : Y.functionField := g.toMul
  have val (t : CodimensionOnePoint Y) : M t = Y.ord z (t : Y) := by
    rw [← hg]
    change coeff _ _ = _
    rw [OrderSystem.coeff_principalDivisor, OrderSystem.ofScheme_ord, orderAt_apply]
  have alg : z ∈ algebraicClosure l Y.functionField := by
    apply (constant_criterion (k := l) (K := l) z).mpr
    intro t
    have := IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
    exact Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg ((val t) ▸ coeff_nonneg pos t)
  apply ne
  apply le_antisymm _ pos
  apply Finsupp.le_def.mpr
  intro t
  have low := regular_order t
    ((constant_criterion (k := l) (K := l) z⁻¹).mp (inv_mem alg) t)
  rw [Scheme.ord_inv] at low
  rw [val, Finsupp.zero_apply]
  exact neg_nonneg.mp low

end Surfaces.Red.Canonical
