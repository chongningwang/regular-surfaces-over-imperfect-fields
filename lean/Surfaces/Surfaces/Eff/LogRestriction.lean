/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LineObstruction

/-! # Restricting a logarithmic cocycle by the adjoint cotangent map -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.Topology.CechOne Scheme.Modules

namespace Surfaces.Eff.LocalFrames

universe u

variable {X Y : Scheme.{u}} {L : InvertibleSheaf X} {ι : Type u} {D : ι → X.Opens}
  (F : LocalFrames D L) (aff : ∀ i, IsAffineOpen (D i)) (f : Y ⟶ X)

@[expose] def pre (aff : ∀ i, IsAffineOpen (D i)) (f : Y ⟶ X) :
    LocalFrames (fun i ↦ f ⁻¹ᵁ D i) ((InvertibleSheaf.pullback f).obj L) where
  s i := f.pullbackSections L.obj _ (F.s i)
  gen i := (F.gen i).pull (aff i) f

theorem pre_unit (i j : ι) :
    (F.pre aff f).unit i j =
      Units.map (f.app (D i ⊓ D j)).hom.toMonoidHom (F.unit i j) := by
  let a := homOfLE (inf_le_left : D i ⊓ D j ≤ D i)
  let b := homOfLE (inf_le_right : D i ⊓ D j ≤ D j)
  let P := F.pre aff f
  apply Units.ext
  apply injective_smul_of_le_nonvanishingLocus
    ((P.gen i).restrict (homOfLE (inf_le_left : (f ⁻¹ᵁ D i) ⊓ (f ⁻¹ᵁ D j) ≤ f ⁻¹ᵁ D i)))
  refine (P.act i j).trans ?_
  have h := congrArg (f.pullbackSections L.obj (D i ⊓ D j)) (F.act i j)
  rw [LinearMap.map_smulₛₗ, ← f.pullbackSections_restrict L.obj (D i) a,
    ← f.pullbackSections_restrict L.obj (D j) b] at h
  exact h.symm

variable {k K : Type u} [Field k] [Field K] [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of K))] [Algebra k K] {f}
  (sq : CommSq f (Y ↘ Spec (.of K)) (X ↘ Spec (.of k)) (Spec.algebraMap k K))

def adjoint : X.relativeDifferentials k ⟶
    (Scheme.Modules.pushforward f).obj (Y.relativeDifferentials K) :=
  (pullbackPushforwardAdjunction f).homEquiv _ _ (relativeDifferentialsPullbackHom sq)

theorem adjoint_dlog (U : X.Opens) (a : Γ(X, U)ˣ) :
    (adjoint sq).app U (dlog k a) =
      (show Γ(Y.relativeDifferentials K, f ⁻¹ᵁ U) from
        dlog K (Units.map (f.app U).hom.toMonoidHom a)) := by
  rw [adjoint, pullbackPushforwardAdjunction_homEquiv_app_apply]
  unfold dlog
  erw [LinearMap.map_smulₛₗ, Scheme.Modules.Hom.app_smul]
  exact congrArg (fun x ↦ f.app U (a⁻¹).val • x)
    (relativeDifferentialsPullbackHom_app_pullbackSections_d sq U a.val)

abbrev cechSpace (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {ι : Type u} (D : ι → X.Opens) :=
  ((cechComplexFunctor D).obj (forms k X)).homology 1

def restrictionKernel (D : ι → X.Opens) : Submodule k (cechSpace k D) :=
  LinearMap.ker (HomologicalComplex.homologyMap ((cechComplexFunctor D).map
    ((sectionsBasePresheafFunctor k).map (adjoint sq))) 1).hom

include aff in
theorem mem_kernel_iff :
    toHomology _ _ (F.cocycle k) ∈ restrictionKernel sq D ↔
      ∃ b, (F.pre aff f).Potential K b := by
  rw [restrictionKernel, LinearMap.mem_ker]
  let φ := (sectionsBasePresheafFunctor k).map (adjoint sq)
  change HomologicalComplex.homologyMap ((cechComplexFunctor D).map φ) 1
    (toHomology _ _ (F.cocycle k)) = 0 ↔ _
  rw [← toHomology_cocyclesMap₁OfHom, toHomology_eq_zero_iff]
  apply exists_congr
  intro b
  rw [funext_iff]
  simp only [funext_iff, d₀₁_apply, cocyclesMap₁OfHom_apply_coe, cochainsMap₁OfHom_apply]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [pre_unit]
  exact (congrArg (fun z ↦ _ = z) (adjoint_dlog sq _ (F.unit i j))).to_iff

end Surfaces.Eff.LocalFrames
