/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ProductRectangle
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-! # Dimension of a product with a binary cover
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial Algebra.TensorProduct
open scoped TensorProduct

noncomputable section

namespace Binary

variable {k : Type u} [Field k] (D : Binary k) (i : Fin 2)
  (S : Type u) [CommRing S] [Algebra k S]

theorem chart_dimension [Nontrivial S] [IsNoetherianRing S] :
    ringKrullDim (S ⊗[k] D.Chart i) = ringKrullDim S + 1 := by
  let E := D.base S
  let b := RootAlgebra.basis E.r (E.branch i) E.pos
  have : Module.Finite S[X] (E.Chart i) := Module.Finite.of_basis b
  have : Module.Free S[X] (E.Chart i) := Module.Free.of_basis b
  have : Nonempty (Fin E.r) := ⟨⟨0, E.pos⟩⟩
  have : Nontrivial (E.Chart i) := b.repr.toEquiv.nontrivial
  rw [ringKrullDim_eq_of_ringEquiv (D.chartEquiv i S).toRingEquiv,
    TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := S[X]),
    Polynomial.ringKrullDim_of_isNoetherianRing]

open MonoidalCategory

theorem product_dimension (A : Over (Spec (.of k))) [IsIntegral A.left]
    [LocallyOfFiniteType A.hom] (dim : topologicalKrullDim A.left = 1)
    [IsIntegral (A ⊗ D.obj).left] :
    topologicalKrullDim (A ⊗ D.obj).left = 2 := by
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  obtain ⟨U, hu, non, alg, _, _, hw⟩ := exists_affineOpen_isFractionRing (k := k) (X := A.left)
  let R := Γ(A.left, U)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hu⟩
  have d : ringKrullDim R = 1 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).symm.trans
      ((topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType A.hom
        hu.fromSpec.isOpenEmbedding).trans dim)
  let j := Rectangle.map A.hom D.obj.hom hu.fromSpec (D.ι 0) hw (D.ι_over 0)
  have : IsOpenImmersion j := Rectangle.immersion _ _ _ _ hw (D.ι_over 0)
  have : IsProper D.obj.hom := D.proper
  have : LocallyOfFiniteType (A ⊗ D.obj).hom := by rw [Over.tensorObj_hom]; infer_instance
  have top := topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    (A ⊗ D.obj).hom j.isOpenEmbedding
  rw [← top]
  change topologicalKrullDim (PrimeSpectrum (R ⊗[k] D.Chart 0)) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, D.chart_dimension, d]
  norm_num

end Binary

end

end Surfaces.Eff
