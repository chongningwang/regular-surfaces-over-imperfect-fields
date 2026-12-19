/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PolynomialPaths
public import Surfaces.Eff.Albanese
public import TauCeti.RingTheory.Spectrum.Prime.Topology

/-! # Constancy on an affine chart joined by polynomial paths
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial
open scoped TensorProduct

noncomputable section

variable {k R S : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace PolynomialPaths

variable {P : Over (Spec (.of k))} (h : PolynomialPaths k R)
    (t : ParaAbelian k P.hom) (g : SpecOver k R ⟶ P)

include h t in
theorem agree {F : Type u} [Field F] [Algebra k F] [IsAlgClosed F]
    (a b : R →ₐ[k] F) : specMap a ≫ g = specMap b ≫ g := by
  obtain ⟨q, e, d⟩ := h.join a b
  rw [← e, ← d, ← specMap_comp, ← specMap_comp, Category.assoc, Category.assoc]
  apply Over.OverMorphism.ext
  have eq : (specMap q ≫ g).left ≫ P.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F F[X])) ≫ (SpecOver k F).hom := by
    rw [Over.w]
    change Spec.map (CommRingCat.ofHom (algebraMap k F[X])) = _ ≫
      Spec.map (CommRingCat.ofHom (algebraMap k F))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  exact t.endpoints _ eq 0 1

include h t in
theorem constant [IsDomain R] (b : R →ₐ[k] AlgebraicClosure k) :
    ∃ T : Set P.left, IsClosed T ∧ T.Subsingleton ∧ Set.range g.left ⊆ T := by
  let K := AlgebraicClosure k
  let F := AlgebraicClosure (FractionRing R)
  let a := IsScalarTower.toAlgHom k R F
  let e : K →ₐ[k] F := IsAlgClosed.lift
  let w := specMap b ≫ g
  have := t.1
  have : IsIntegralHom (SpecOver k K).hom :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : UniversallyClosed (w.left ≫ P.hom) := by rw [Over.w]; infer_instance
  have : UniversallyClosed w.left := .of_comp_of_isSeparated _ P.hom
  have den : DenseRange (specMap a).left := by
    have inj : Function.Injective a := by
      change Function.Injective (algebraMap R F)
      rw [IsScalarTower.algebraMap_eq R (FractionRing R) F]
      exact (algebraMap (FractionRing R) F).injective.comp
        (IsFractionRing.injective R (FractionRing R))
    exact RingHom.denseRange_comap_of_injective a.toRingHom inj
  have sub : (Set.range w.left).Subsingleton :=
    Set.subsingleton_range (show Spec (.of K) → P.left from w.left)
  refine ⟨_, w.left.isClosedMap.isClosed_range, sub, ?_⟩
  rintro _ ⟨r, rfl⟩
  refine den.induction_on (p := fun x ↦ g.left x ∈ Set.range w.left) r
    (w.left.isClosedMap.isClosed_range.preimage g.left.continuous) (fun z ↦ ?_)
  have eq : specMap a ≫ g = specMap e ≫ w := by
    rw [h.agree t g a (e.comp b), ← specMap_comp, Category.assoc]
  change (specMap a ≫ g).left z ∈ _
  rw [eq]
  exact Set.mem_range_self ((specMap e).left z)

end PolynomialPaths

end

end Surfaces.Eff
