/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.PureBase

/-! # Independence of exterior products with a basis in one factor -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory
open scoped TensorProduct

namespace Surfaces.Eff.ProductTrace

universe u

variable {X Y Z : Scheme.{u}} {p : Z ⟶ X} {q : Z ⟶ Y}
  {I : Type u} [Fintype I]


variable {k : Type u} [Field k] [X.Over (Spec (.of k))] {a : X ⟶ Spec (.of k)}
    {d : Y ⟶ Spec (.of k)}

theorem independent_products (H : IsPullback p q a d) [IsProper a]
    (ha : X ↘ Spec (.of k) = a) (M : X.Modules) [M.IsQuasicoherent]
    (b : Module.Basis I k Γ(M, ⊤)) (Q : InvertibleSheaf Y) (t : I → Γ(Q.obj, ⊤))
    (zero : ∑ i, tmulRight ((pullback p).obj M) (q.pullbackSections Q.obj ⊤ (t i))
      (p.pullbackSections M ⊤ (b i)) = 0) : ∀ i, t i = 0 := by
  intro j
  apply TopCat.Presheaf.IsSheaf.section_ext Q.obj.isSheaf
  intro y _
  obtain ⟨U, hy, hu, e, gen⟩ := affine_frame Q y
  let u : U ⟶ ⊤ := homOfLE le_top
  refine ⟨U, le_top, hy, ?_⟩
  choose r hr using fun i ↦ (gen.coeff (Q.obj.presheaf.map u.op (t i))).exists
  have vanish : ∀ i, r i = 0 := by
    apply independent_pull H ha M b hu
    let N := (pullback p).obj M
    let L := (pullback q).obj Q.obj
    let v := (TopologicalSpace.Opens.map q.base).map u
    have basis : q ⁻¹ᵁ U ≤ L.nonvanishingLocus (q.pullbackSections Q.obj U e) := gen.pull hu q
    have inj := (bijective_tmulRight N (q.pullbackSections Q.obj U e) (by
      simpa only [Category.comp_id] using
        (le_nonvanishingLocus_iff _ (𝟙 _)).mp basis)).injective
    apply inj
    rw [map_sum, map_zero]
    have h := congrArg ((N ⊗ L).presheaf.map v.op) zero
    rw [map_sum, map_zero] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
    erw [map_tmulRight N (L := L) v, q.pullbackSections_restrict Q.obj ⊤ u, ← hr,
      (q.pullbackSections Q.obj U).map_smulₛₗ,
      tmulRight_smul, LinearMap.map_smul, Scheme.Hom.pullbackSectionsLE_apply]
    rfl
  change Q.obj.presheaf.map u.op (t j) = Q.obj.presheaf.map u.op 0
  rw [← hr, vanish, zero_smul, map_zero]

end Surfaces.Eff.ProductTrace
