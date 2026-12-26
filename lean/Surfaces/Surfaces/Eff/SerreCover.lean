/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ResolutionDimension
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections

/-! # Checking relative vanishing on one affine cover -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.RelativeSerreVanishing

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] (M : X.Modules) [M.IsQuasicoherent]

theorem sections (U : Y.Opens) (hu : IsAffineOpen U) :
    Subsingleton (Cohomology (M.restrict (f ⁻¹ᵁ U).ι) 1) ↔
      Subsingleton Γ((f.higherDirectImage 1).obj M, U) := by
  have d := cohomologyOnOpensRangeIso (f ⁻¹ᵁ U).ι M 1
  rw [Scheme.Opens.opensRange_ι] at d
  let e := d.symm.addCommGroupIsoToAddEquiv.trans (f.higherDirectImageSectionsAddEquiv M 1 hu)
  exact e.toEquiv.subsingleton_congr

/-- The first higher direct image is quasi-coherent. If its sections vanish on
one affine cover, the zero endomorphism is epi, hence every section vanishes. -/
theorem all_affines {ι : Type u} (V : ι → Y.Opens) (aff : ∀ i, IsAffineOpen (V i))
    (cover : (⨆ i, V i) = ⊤)
    (van : ∀ i, Subsingleton (Cohomology (M.restrict (f ⁻¹ᵁ V i).ι) 1))
    (U : Y.Opens) (hu : IsAffineOpen U) :
    Subsingleton (Cohomology (M.restrict (f ⁻¹ᵁ U).ι) 1) := by
  let N := (f.higherDirectImage 1).obj M
  have : Epi (0 : N ⟶ N) := by
    apply Hom.epi_of_forall_surjective_app _ aff cover
    intro i x
    have := (sections f M (V i) (aff i)).mp (van i)
    exact ⟨0, Subsingleton.elim _ _⟩
  have eq : 𝟙 N = 0 := (cancel_epi (0 : N ⟶ N)).mp (by simp)
  have a := congrArg (fun g : N ⟶ N ↦ g.app U) eq
  rw [Hom.id_app, Hom.zero_app] at a
  apply (sections f M U hu).mpr
  have zero (x : Γ(N, U)) : x = 0 := ConcreteCategory.congr_hom a x
  exact ⟨fun x y ↦ (zero x).trans (zero y).symm⟩

end Surfaces.Eff.RelativeSerreVanishing
