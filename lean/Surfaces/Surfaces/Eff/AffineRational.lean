/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NormalVanishingModel

/-! # Rational modifications on every affine chart of the maximizing model -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

theorem rational_affine [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [IsIntegral Y] [IsNormalScheme Y] (dim : topologicalKrullDim Y = 2)
    (U : Y.Opens) (van : ∀ {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z]
      (g : Z ⟶ Y) [IsModification g], Subsingleton (cohomologyOn (unit Z) 1 (g ⁻¹ᵁ U))) :
    RationalModifications U.toScheme := by
  intro D _ _ f _
  have : Nonempty U := ⟨f (genericPoint D)⟩
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (Y ↘ Spec (.of k))
  let : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ Y ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType (U.toScheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ Y ↘ Spec (.of k)))
  have : IsNormalScheme U.toScheme := .of_isOpenImmersion U.ι
  have : IsNoetherian U.toScheme := isNoetherian_of_finiteType U.ι
  have du := (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    (Y ↘ Spec (.of k)) U.ι.isOpenEmbedding).trans dim
  obtain ⟨fin, cl⟩ := noniso_finite (k := k) f du
  let S := U.ι '' (f.isoLocus : Set U.toScheme)ᶜ
  have closed : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    apply (fin.image U.ι).isClosed_biUnion
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ U.ι ⁻¹' closedPoints Y
    rw [U.ι.isOpenEmbedding.preimage_closedPoints]
    exact cl x hx
  let V : Y.Opens := ⟨Sᶜ, closed.isOpen_compl⟩
  have sub : f.isoLocus ≤ U.ι ⁻¹ᵁ V := by
    rintro x hx ⟨y, hy, eq⟩
    exact hy (U.ι.isOpenEmbedding.injective eq ▸ hx)
  have : Nonempty V := by
    obtain ⟨A, d, _, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := f)
    obtain ⟨x, hx⟩ := d.nonempty
    exact ⟨⟨U.ι x, sub ((f.le_isoLocus_iff.mpr iso) hx)⟩⟩
  have iso : IsIso (f ∣_ U.ι ⁻¹ᵁ V) := by
    apply f.le_isoLocus_iff.mp
    intro x hx
    exact by_contra fun h ↦ hx ⟨x, h, rfl⟩
  have cover : U ⊔ V = ⊤ := by
    apply top_unique
    intro y _
    apply or_iff_not_imp_left.mpr
    rintro out ⟨x, _, rfl⟩
    exact out x.property
  exact extend_chart_h1 U V cover (fun g ↦ van g) f

theorem HeightCover.rational_model [X.Over (Spec (.of k))]
    {p : ℕ} [Fact p.Prime] [CharP k p] (b : HeightCover k X p) (r : RegularSurface k X) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z) (π : Z ⟶ b.Y),
      IsModification π ∧ HasAmpleLine Z ∧
      ∀ U : Z.Opens, IsAffineOpen U → RationalModifications U.toScheme := by
  obtain ⟨Z, i, n, π, m, amp, van⟩ := b.vanishing_model r
  refine ⟨Z, i, n, π, m, amp, fun U aff ↦ ?_⟩
  let : Z.Over (Spec (.of b.F)) := ⟨π ≫ b.Y ↘ Spec (.of b.F)⟩
  have : IsProper (Z ↘ Spec (.of b.F)) :=
    inferInstanceAs (IsProper (π ≫ b.Y ↘ Spec (.of b.F)))
  have dim := ((IsModification.birational π).topologicalKrullDim_eq_of_locallyOfFiniteType
    (Z ↘ Spec (.of b.F)) (b.Y ↘ Spec (.of b.F))).trans (b.dimension r)
  intro D _ _ f _
  exact rational_affine (Y := Z) (k := b.F) dim U (fun g ↦ van g U aff) f

end Surfaces.Eff
