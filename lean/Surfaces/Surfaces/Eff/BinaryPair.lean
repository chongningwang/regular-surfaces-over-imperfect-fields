/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinarySurface
public import Surfaces.Eff.RootDerivation

/-! # Products of two regular covers with independent parameters
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

variable {k : Type u} [Field k]
open scoped TensorProduct

namespace Binary

variable {D E : Binary k}

/-- Regularity of the second binary cover over the two coordinate rings
of the first suffices for regularity on all four charts of the product. -/
theorem pair_regular (hd : D.Parameters)
    (he : ∀ i, (E.base (D.Chart i)).Parameters) :
    TauCeti.AlgebraicGeometry.IsRegular (D.obj ⊗ E.obj).left := by
  have h : IsProper (D.obj ⊗ E.obj).hom := by rw [Over.tensorObj_hom]; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian (D.obj ⊗ E.obj).hom
  constructor
  intro p
  obtain ⟨i, hi⟩ := D.covered ((fst D.obj E.obj).left p)
  obtain ⟨j, hj⟩ := E.covered ((snd D.obj E.obj).left p)
  have := hd.chart i
  have := (he i).chart j
  have : IsRegularRing (D.Chart i ⊗[k] E.Chart j) :=
    IsRegularRing.of_ringEquiv (E.chartEquiv j (D.Chart i)).symm.toRingEquiv
  exact Rectangle.regular (D.curve ↘ Spec (.of k)) (E.curve ↘ Spec (.of k)) (D.ι i) (E.ι j)
    (D.ι_over i) (E.ι_over j) hi hj

theorem pair (hd : D.Parameters)
    (he : ∀ i, (E.base (D.Chart i)).Parameters) : SurfaceOver (D.obj ⊗ E.obj) := by
  have : IsIntegral D.obj.left := hd.curve.toIsIntegral
  exact E.product D.obj D.dimension D.ample (pair_regular hd he)

theorem pair_cusp (hd : D.Parameters) {b : k} (δ : Derivation ℤ k k)
    (ha : δ D.a = 0) (hc : δ D.b = 0) (hb : δ b = 1) :
    SurfaceOver (D.obj ⊗ (cusp b).obj) := by
  apply pair hd
  intro i
  obtain ⟨d, e⟩ := D.extends_chart i δ ha hc
  have eq : (cusp b).base (D.Chart i) = cusp (algebraMap k _ b) := by
    simp [cusp, base]
  rw [eq]
  exact cusp_parameters d (by erw [e, hb, map_one])

end Binary

end

end Surfaces.Eff
