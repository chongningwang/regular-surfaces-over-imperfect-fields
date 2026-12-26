/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DenseOrbitQuotient
public import Surfaces.Eff.OrbitChart
public import Surfaces.Eff.ModelSurface

/-! # Geometric reducedness for diagonal quotients of the four models -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj


open Polynomial

namespace Binary.Model

variable {k : Type u} [Field k] {A Z : Over (Spec (.of k))} {n : ℕ} {M : Model k n}
  {d : PointAction (Mu.group k n) A} {q : A ⊗ M.data.obj ⟶ Z}

private theorem separated (C : Over (Spec (.of k))) [IsProper C.hom]
    (K : Type u) [Field K] [Algebra k K] :
    QuasiSeparatedSpace (SpecOver k K ⊗ C).left := by
  have : IsProper (fst (SpecOver k K) C).left := by rw [Over.fst_left]; infer_instance
  have : IsLocallyNoetherian (SpecOver k K).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of K)))
  have := LocallyOfFiniteType.isLocallyNoetherian (fst (SpecOver k K) C).left
  infer_instance

theorem reduced [IsProper Z.hom] [IsProper A.hom] [Smooth A.hom]
    (g : FiniteTorsor (H := Mu.group k n)
      (PointAction.prod (H := Mu.group k n) d M.weights.action) q)
    (h : M.data.Full n M.weights.wx M.weights.wy) : GeometricallyReduced Z.hom := by
  rw [AlgebraicGeometry.geometricallyReduced_iff,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let F := FractionRing K[X]
  let L := AlgebraicClosure F
  let i : K[X] →ₐ[K] L := (IsScalarTower.toAlgHom K F L).comp (IsScalarTower.toAlgHom K K[X] F)
  have inj : Function.Injective i := (algebraMap F L).injective.comp
    (IsFractionRing.injective K[X] F)
  have : IsIntegral M.data.obj.left := M.regular.curve.toIsIntegral
  obtain ⟨s, x, dense⟩ := Full.dense (w := M.weights) h i inj
  have := separated M.data.obj K
  have := separated Z K
  have : CompactSpace (A ⊗ SpecOver k L).left :=
    inferInstanceAs (CompactSpace (Limits.pullback A.hom (Spec.algebraMap k L) : Scheme))
  have : IsReduced (SpecOver k L).left := inferInstanceAs (IsReduced (Spec (.of L)))
  have : CompactSpace (SpecOver k (Mu.Ring L n)).left :=
    inferInstanceAs (CompactSpace (Spec (.of (Mu.Ring L n))))
  have red := g.reduced_of_dense_orbit (specMap (IsScalarTower.toAlgHom k K L))
    (specMap (IsScalarTower.toAlgHom k L (Mu.Ring L n))) s x dense
  have : IsReduced (Limits.pullback (Spec.algebraMap k K) Z.hom) := red
  exact isReduced_of_isOpenImmersion (Limits.pullbackSymmetry Z.hom (Spec.algebraMap k K)).hom

end Binary.Model

end Surfaces.Eff
