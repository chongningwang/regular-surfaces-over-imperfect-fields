/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.SurfaceTrace
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import Mathlib.LinearAlgebra.Dual.BaseChange

/-! # The extended trace on line bundles pulled back from the ground field

Naturality of flat base change gives all ground-field functionals. They span
the extended dual. Red's rank equality and flat base change in degrees zero
and two then give injectivity, including on nonreduced scalar extensions.
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass TensorProduct

namespace Surfaces.Eff.TraceExtension

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem span_dual {V W U : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    (e : K ⊗[k] V ≃ₗ[K] W) (F : U →ₗ[K] Module.Dual K W)
    (lift : ∀ φ : Module.Dual k V, ∃ u, ∀ v, F u (e (1 ⊗ₜ v)) = algebraMap k K (φ v)) :
    Function.Surjective F := by
  let _ : Module k W := Module.compHom _ (algebraMap k K)
  have : IsScalarTower k K W := .of_algebraMap_smul fun _ _ ↦ rfl
  let j := (e.toLinearMap.restrictScalars k).comp (TensorProduct.mk k K V 1)
  have bc : IsBaseChange K j := IsBaseChange.of_equiv e (fun _ ↦ rfl)
  intro ψ
  induction ψ using bc.dual.inductionOn with
  | tmul φ =>
    obtain ⟨u, hu⟩ := lift φ
    refine ⟨u, bc.algHom_ext _ _ ?_⟩
    intro v
    rw [bc.toDual_comp_apply]
    exact hu v
  | smul a ψ ih =>
    obtain ⟨x, rfl⟩ := ih
    exact ⟨a • x, map_smul F a x⟩
  | add ψ χ ih jh =>
    obtain ⟨x, rfl⟩ := ih
    obtain ⟨y, rfl⟩ := jh
    exact ⟨x + y, map_add F x y⟩

variable {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
    {g : Y ⟶ X} (sq : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.algebraMap k K)) [CompactSpace X] [QuasiSeparatedSpace X]
    {ω : InvertibleSheaf X} (tr : Cohomology ω.obj 2 →ₗ[k] k)

/-- Extend the trace by the canonical flat base change isomorphism. -/
def extend : Cohomology ((Scheme.Modules.pullback g).obj ω.obj) 2 →ₗ[K] K :=
  (Module.Dual.baseChange K tr).comp (cohomologyBaseChangeLinearEquiv sq ω.obj 2).symm.toLinearMap

theorem extend_apply (x : Cohomology ω.obj 2) :
    extend sq tr (g.cohomologyPullback ω.obj 2 x) = algebraMap k K (tr x) := by
  have e : cohomologyBaseChangeLinearEquiv sq ω.obj 2 (1 ⊗ₜ x) =
      g.cohomologyPullback ω.obj 2 x := by rw [cohomologyBaseChangeLinearEquiv_tmul, one_smul]
  rw [← e, extend, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_one]

private theorem extend_natural (L : InvertibleSheaf X) (f : L.obj ⟶ ω.obj)
    (x : Cohomology L.obj 2) :
    extend sq tr (cohomologyMapBaseLinear K Y ((Scheme.Modules.pullback g).map f) 2
      (cohomologyBaseChangeLinearEquiv sq L.obj 2 (1 ⊗ₜ x))) =
        algebraMap k K (tr (cohomologyMapBaseLinear k X f 2 x)) := by
  rw [cohomologyBaseChangeLinearEquiv_tmul, one_smul, coe_cohomologyMapBaseLinear,
    coe_cohomologyMapBaseLinear]
  exact (congrArg (extend sq tr) (g.cohomologyPullback_cohomologyMap f 2 x).symm).trans
    (extend_apply sq tr (cohomologyMap f 2 x))

open Trace in
private theorem perfect_of_lift {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (L M W : InvertibleSheaf Y) (t : Cohomology W.obj 2 →ₗ[K] K)
    (e : K ⊗[k] V ≃ₗ[K] Cohomology L.obj 2) (eq : mk L * mk M = mk W)
    [FiniteDimensional K (Cohomology L.obj 2)] [FiniteDimensional K (Cohomology M.obj 0)]
    (dim : Module.finrank K (Cohomology L.obj 2) = Module.finrank K (Cohomology M.obj 0))
    (lift : ∀ φ : Module.Dual k V, ∃ f : L.obj ⟶ W.obj,
      ∀ v, t (cohomologyMapBaseLinear K Y f 2 (e (1 ⊗ₜ v))) = algebraMap k K (φ v)) :
    Function.Bijective (fun f : L.obj ⟶ W.obj ↦ t.comp (cohomologyMapBaseLinear K Y f 2)) := by
  obtain ⟨iso⟩ := mk_eq_mk_iff.mp ((mk_tensorProduct L M).trans eq)
  let i := (InvertibleSheaf.tensorProductObjIso L M).symm ≪≫ iso
  let F : Γ(M.obj, ⊤) →ₗ[K] Module.Dual K (Cohomology L.obj 2) :=
    { toFun := fun s ↦ t.comp (cohomologyMapBaseLinear K Y (multiply L M s ≫ i.hom) 2)
      map_add' := fun s u ↦ by
        rw [multiply_add, Preadditive.add_comp, cohomologyMapBaseLinear_add, LinearMap.comp_add]
      map_smul' := fun r s ↦ by
        rw [base_smul_globalSections, multiply_smul, Category.assoc, cohomologyMapBaseLinear_comp]
        ext z
        simp only [LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply]
        rw [← LinearMap.map_smul, ← LinearMap.map_smul, base_smul_cohomology, cohomology_smul]
        simp only [cohomologyMapBaseLinear_apply] }
  have bij : Function.Bijective (fun s : Γ(M.obj, ⊤) ↦ multiply L M s ≫ i.hom) :=
    (Iso.homCongr (Iso.refl L.obj) i).bijective.comp (multiply_bijective L M)
  have onto : Function.Surjective F := by
    apply span_dual e
    intro φ
    obtain ⟨f, hf⟩ := lift φ
    obtain ⟨s, rfl⟩ := bij.2 f
    exact ⟨s, hf⟩
  have := Module.Finite.of_surjective (cohomologyZeroBaseLinearEquiv K Y M.obj).toLinearMap
    (cohomologyZeroBaseLinearEquiv K Y M.obj).surjective
  have rank :
      Module.finrank K Γ(M.obj, ⊤) = Module.finrank K (Module.Dual K (Cohomology L.obj 2)) := by
    rw [Subspace.dual_finrank_eq, dim, finrank_cohomology_zero_eq_finrank_globalSections]
  apply (Function.Bijective.of_comp_iff _ bij).mp
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr onto, onto⟩

theorem perfect (h : RegularSurface k X)
    (ht : ∀ M : X.Modules, M.IsFinitePresentation →
      Function.Bijective (fun f : M ⟶ ω.obj ↦ tr.comp (cohomologyMapBaseLinear k X f 2)))
    (L : InvertibleSheaf X) :
    Function.Bijective (fun f : (Scheme.Modules.pullback g).obj L.obj ⟶
      (Scheme.Modules.pullback g).obj ω.obj ↦
      (extend sq tr).comp (cohomologyMapBaseLinear K Y f 2)) := by
  let M := ω.tensorProduct L.dual
  have eq : mk L * mk M = mk ω := by
    rw [mk_tensorProduct, ← inv_mk, mul_comm (mk ω), mul_inv_cancel_left]
  have := h.coherent_finite L.obj 2
  have := h.coherent_finite M.obj 0
  let P := InvertibleSheaf.pullback g
  have : FiniteDimensional K (Cohomology (P.obj L).obj 2) :=
    finiteDimensional_cohomology_pullback_of_isPullback sq L.obj 2
  have : FiniteDimensional K (Cohomology (P.obj M).obj 0) :=
    finiteDimensional_cohomology_pullback_of_isPullback sq M.obj 0
  refine perfect_of_lift (P.obj L) (P.obj M) (P.obj ω) (extend sq tr)
    (cohomologyBaseChangeLinearEquiv sq L.obj 2) ?_ ?_ ?_
  · simp only [P, ← pullback_mk, ← pullback_mul, eq]
  · exact (finrank_cohomology_pullback_eq_of_isPullback sq L.obj 2).trans
      ((Trace.ranks L M h ⟨tr, ht⟩ eq).trans
        (finrank_cohomology_pullback_eq_of_isPullback sq M.obj 0).symm)
  · intro φ
    obtain ⟨f, rfl⟩ := (ht L.obj inferInstance).2 φ
    exact ⟨(Scheme.Modules.pullback g).map f, extend_natural sq tr L f⟩

end Surfaces.Eff.TraceExtension
