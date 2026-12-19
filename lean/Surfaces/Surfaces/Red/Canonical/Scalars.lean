/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Global

/-! # Changing the field of definition of the trace -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Red.Canonical

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Scalar extension on functionals via a generator of the dual of K over k.
There is no separability hypothesis. -/
def raiseForm (τ : (K →ₗ[k] k) ≃ₗ[k] K)
    (act : ∀ z φ, τ (φ.comp (LinearMap.mul k _ z)) = z * τ φ)
    {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
    (l : V →ₗ[k] k) : V →ₗ[K] K := by
  let φ (v : V) := l.comp (LinearMap.toSpanSingleton K V v |>.restrictScalars k)
  refine { toFun := fun v ↦ τ (φ v)
           map_add' := fun x y ↦ ?_
           map_smul' := fun c x ↦ ?_ }
  · rw [← map_add]
    apply congrArg τ
    ext c
    exact (congrArg l (smul_add c x y)).trans (map_add l _ _)
  rw [RingHom.id_apply, smul_eq_mul, ← act]
  apply congrArg τ
  ext b
  exact congrArg l ((mul_smul b c x).symm.trans (congrArg (· • x) (mul_comm _ _)))

theorem raise_bijective (τ : (K →ₗ[k] k) ≃ₗ[k] K)
    (act : ∀ z φ, τ (φ.comp (LinearMap.mul k _ z)) = z * τ φ)
    (V : Type u) [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] :
    Function.Bijective (raiseForm τ act (V := V)) := by
  let ell := τ.symm 1
  have left (l : V →ₗ[k] k) (v) : τ.symm (raiseForm τ act l v) 1 = l v := by
    unfold raiseForm
    simp
  constructor
  · intro l m eq
    ext v
    rw [← left l, eq, left]
  intro g
  refine ⟨ell.comp (g.restrictScalars k), ?_⟩
  ext v
  have eq : τ (ell.comp (LinearMap.mul k _ (g v))) = g v := by
    rw [act, show τ ell = 1 from τ.apply_symm_apply _, mul_one]
  refine Eq.trans ?_ eq
  apply congrArg τ
  ext z
  change ell (g (z • v)) = ell (g v * z)
  rw [_root_.map_smul, smul_eq_mul, mul_comm]

theorem TopDual.over [FiniteDimensional k K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
    {R : Y.Modules} (h : TopDual k Y R)
    (comp : (Y ↘ Spec (.of K)) ≫ Spec.algebraMap k K = Y ↘ Spec (.of k)) :
    TopDual K Y R := by
  obtain ⟨τ, act⟩ := dual_frame k K
  obtain ⟨tr, ht⟩ := h
  have tower (M : Y.Modules) : IsScalarTower k K (Cohomology M 2) :=
    isScalarTower_cohomology_of_comp_eq comp M 2
  have := tower R
  refine ⟨raiseForm τ act tr, fun M fin ↦ ?_⟩
  have := tower M
  have bij := (raise_bijective τ act (Cohomology M 2)).comp (ht M fin)
  have eq : (raiseForm τ act (V := Cohomology M 2) ∘
      (fun b : M ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k Y b 2))) =
      fun b : M ⟶ R ↦ (raiseForm τ act tr).comp (cohomologyMapBaseLinear K Y b 2) := by
    funext b
    ext x
    unfold raiseForm
    apply congrArg τ
    ext z
    change tr (cohomologyMapBaseLinear k Y b 2 (z • x)) =
      tr (z • cohomologyMapBaseLinear K Y b 2 x)
    rw [← _root_.map_smul, cohomologyMapBaseLinear_apply, cohomologyMapBaseLinear_apply]
  exact eq ▸ bij

end Surfaces.Red.Canonical
