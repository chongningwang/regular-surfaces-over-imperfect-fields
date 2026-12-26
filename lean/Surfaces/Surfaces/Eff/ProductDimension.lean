/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.ProductRectangle
public import Surfaces.Eff.ProductDuality
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-! # Dimension of a product over a field without geometric integrality -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory
open scoped TensorProduct

namespace Surfaces.Eff

universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private theorem chart_at (f : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType f]
    (x : X) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra.FiniteType k R)
      (j : Spec (.of R) ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)) ∧
      ringKrullDim R = topologicalKrullDim X := by
  obtain ⟨_, ⟨U, hu, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hu : IsAffineOpen U := hu
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  let _ : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := f.finiteType_ΓSpecIso_inv_comp_appLE hu
  refine ⟨Γ(X, U), inferInstance, inferInstance, this, hu.fromSpec, inferInstance, ?_, ?_, ?_⟩
  · rwa [hu.range_fromSpec]
  · rw [hu.fromSpec_comp_eq_SpecMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  · exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans
      (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType f
        hu.fromSpec.isOpenEmbedding)

theorem dimension_product (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    topologicalKrullDim (Limits.pullback f g : Scheme) =
      topologicalKrullDim X + topologicalKrullDim Y := by
  choose R cr ar fr j oj hj ej dj using chart_at f
  choose S cs ac fs l ol hl el dl using chart_at g
  let I := X × Y
  let t (i : I) := Rectangle.map f g (j i.1) (l i.2) (ej i.1) (el i.2)
  have cov : ∀ p : ↥(Limits.pullback f g), ∃ i : I, p ∈ Set.range (t i) := by
    intro p
    refine ⟨(Limits.pullback.fst f g p, Limits.pullback.snd f g p), ?_⟩
    unfold t
    rw [Rectangle.range]
    exact ⟨hj _, hl _⟩
  have emb (i : I) : Topology.IsOpenEmbedding (t i) := (t i).isOpenEmbedding
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun i ↦ ⇑(t i)) emb cov]
  have dim (i : I) : topologicalKrullDim (PrimeSpectrum (R i.1 ⊗[k] S i.2)) =
      topologicalKrullDim X + topologicalKrullDim Y := by
    have : IsNoetherianRing (R i.1) := Algebra.FiniteType.isNoetherianRing k _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType, dj, dl]
  exact (iSup_congr dim).trans (iSup_const (ι := I))

end Surfaces.Eff
