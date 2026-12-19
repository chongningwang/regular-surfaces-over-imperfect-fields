/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GenericGraph

/-! # A tensor product calculation on a regular curve

For a vector bundle V of rank r the function χ(V ⊗ M) − r χ(M)
is additive on coherent sheaves and vanishes on modules of finite
support. The graph construction makes it an invariant of the generic
isomorphism class.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules Limits MonoidalCategory

namespace EulerTensor

variable {X : Scheme.{u}} (k : Type u) [Field k] [X.Over (Spec (.of k))]
  {r : ℕ} (V : FiniteLocallyFreeSheaf.FixedRank X r)

@[expose] noncomputable def diff (M : X.Modules) : ℤ :=
  eulerCharBelow k X (V.obj.obj ⊗ M) 2 - r * eulerCharBelow k X M 2

variable [X.IsCurveOver k]

theorem zero {M : X.Modules} [M.IsFinitePresentation] {U : X.Opens} [Nonempty U]
    (h : IsZero (M.restrict U.ι)) : diff k V M = 0 :=
  sub_eq_zero.mpr (eulerCharBelow_tensor_of_finite_support k V M
    (finite_support_of_open (k := k) h) 2)

variable [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

theorem add_euler {S : ShortComplex X.Modules} (h : S.ShortExact)
    [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation] :
    eulerCharBelow k X S.X₂ 2 = eulerCharBelow k X S.X₁ 2 + eulerCharBelow k X S.X₃ 2 :=
  eulerCharBelow_eq_add k h 2
    (fun i _ _ ↦ finiteDimensional_cohomology_of_isCurveOver k S.X₁ i)
    (fun i _ ↦ finiteDimensional_cohomology_of_isCurveOver k S.X₂ i)
    (subsingleton_cohomology_of_two_le_of_isCurveOver k S.X₁ _ le_rfl)

theorem add {S : ShortComplex X.Modules} (h : S.ShortExact)
    [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation] :
    diff k V S.X₂ = diff k V S.X₁ + diff k V S.X₃ := by
  have : (S.map (tensorLeft V.obj.obj)).X₁.IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
  have : (S.map (tensorLeft V.obj.obj)).X₂.IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
  have t : eulerCharBelow k X (V.obj.obj ⊗ S.X₂) 2 =
      eulerCharBelow k X (V.obj.obj ⊗ S.X₁) 2 + eulerCharBelow k X (V.obj.obj ⊗ S.X₃) 2 :=
    add_euler k (shortExact_map_tensorLeft V.obj.obj h)
  unfold diff
  rw [t, add_euler k h]
  ring

variable {M N : X.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation]
  {U : X.Opens} [Nonempty U]

theorem map (f : M ⟶ N) (h : IsIso ((restrictFunctor U.ι).map f)) :
    diff k V M = diff k V N := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let p := Abelian.factorThruImage f
  let i := Abelian.image.ι f
  let R := restrictFunctor U.ι
  have fac : R.map p ≫ R.map i = R.map f := by rw [← R.map_comp, Abelian.image.fac]
  have : Mono (R.map p) := mono_of_mono_fac fac
  have : Epi (R.map i) := epi_of_epi_fac fac
  have kzero : IsZero ((kernel p).restrict U.ι) :=
    (isZero_kernel_of_mono (R.map p)).of_iso (PreservesKernel.iso R p)
  have czero : IsZero ((cokernel i).restrict U.ι) :=
    (isZero_cokernel_of_epi (R.map i)).of_iso (PreservesCokernel.iso R i)
  have : (Abelian.image f).IsFinitePresentation := isFinitePresentation_kernel _
  have : (ShortComplex.kernelSequence p).X₁.IsFinitePresentation :=
    isFinitePresentation_kernel p
  have : (ShortComplex.kernelSequence p).X₂.IsFinitePresentation := ‹M.IsFinitePresentation›
  have : (ShortComplex.cokernelSequence i).X₁.IsFinitePresentation :=
    ‹(Abelian.image f).IsFinitePresentation›
  have : (ShortComplex.cokernelSequence i).X₂.IsFinitePresentation := ‹N.IsFinitePresentation›
  have a : (ShortComplex.kernelSequence p).ShortExact :=
    .mk' (ShortComplex.kernelSequence_exact _) inferInstance inferInstance
  have b : (ShortComplex.cokernelSequence i).ShortExact :=
    .mk' (ShortComplex.cokernelSequence_exact _) inferInstance inferInstance
  have l : diff k V M = diff k V (kernel p) + diff k V (Abelian.image f) := add k V a
  have d : diff k V N = diff k V (Abelian.image f) + diff k V (cokernel i) := add k V b
  rw [l, d, zero k V kzero, zero k V czero, add_zero, zero_add]

theorem congr_open (e : M.restrict U.ι ≅ N.restrict U.ι) : diff k V M = diff k V N := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨P, coh, f, g, l, d⟩ := generic_graph _ e
  exact (map k V f l).symm.trans (map k V g d)

end EulerTensor

end Surfaces.Eff
