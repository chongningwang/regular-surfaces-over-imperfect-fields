/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Local.ChartBasic

/-! # Shrinking the image chart around the contracted point -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}}

open CategoryTheory.Limits RegularSurface

/-- Localizing the isomorphism on sections at one element gives the same
isomorphism on its basic open, including for a nonaffine inverse image. -/
theorem basic_iso {Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] {W : Y.Opens}
    (aff : IsAffineOpen W) [IsIso (f.app W)] (r : Γ(Y, W)) :
    IsIso (f.app (Y.basicOpen r)) := by
  have eq := Scheme.preimage_basicOpen f r
  have := isLocalization_basicOpen_of_qcqs aff.isCompact aff.isQuasiSeparated r
  have := isLocalization_basicOpen_of_qcqs (f.isCompact_preimage aff.isCompact)
    (f.isQuasiSeparated_preimage aff.isQuasiSeparated) (f.app _ r)
  let i := homOfLE (Y.basicOpen_le r)
  let j := homOfLE (X.basicOpen_le (f.app W r))
  let l := homOfLE eq.ge
  have push : IsPushout (f.app W) (Y.presheaf.map i.op) (X.presheaf.map j.op)
      (f.appLE (Y.basicOpen r) (X.basicOpen (f.app W r)) eq.ge) := by
    refine CommRingCat.isPushout_of_isLocalization (f.app W).hom
      (f.appLE (Y.basicOpen r) (X.basicOpen (f.app W r)) eq.ge).hom ?_ (.powers r)
    change CommRingCat.Hom.hom (Y.presheaf.map _ ≫ f.appLE _ _ _) =
      CommRingCat.Hom.hom (f.app W ≫ X.presheaf.map _)
    rw [f.map_appLE, Scheme.Hom.appLE]
  have : IsIso l := ⟨homOfLE eq.le, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have : IsIso (f.app (Y.basicOpen r) ≫ X.presheaf.map l.op) := push.isIso_inr_of_isIso
  exact IsIso.of_isIso_comp_right _ (X.presheaf.map l.op)

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] (h : RegularSurface k X)
  {i : CodimensionOnePoint X}

theorem Image.shrink (B : Image k (prime i) (i : X))
    (chart : SupportingChart h i (B.f ⁻¹ᵁ B.W)) (D : X.Opens)
    (inside : ((prime i).support : Set X) ⊆ D) :
    ∃ W : B.Y.Opens, IsAffineOpen W ∧ B.f (i : X) ∈ W ∧ IsIso (B.f.app W) ∧
      SupportingChart h i (B.f ⁻¹ᵁ W) ∧ B.f ⁻¹ᵁ W ≤ D := by
  have : IsProper (B.f ≫ B.Y ↘ Spec (.of k)) := by
    have eq : B.f ≫ B.Y ↘ Spec (.of k) = X ↘ Spec (.of k) := B.comm
    rw [eq]
    exact h.proper
  have := IsProper.of_comp B.f (B.Y ↘ Spec (.of k))
  let T : B.Y.Opens := ⟨(B.f '' (D : Set X)ᶜ)ᶜ,
    (B.f.isClosedMap _ D.isOpen.isClosed_compl).isOpen_compl⟩
  have mem : B.f (i : X) ∈ T := by
    rintro ⟨x, hx, eq⟩
    exact hx (inside ((B.fibre x).mp eq))
  obtain ⟨r, le, hr⟩ := B.aff.exists_basicOpen_le ⟨_, mem⟩ B.mem
  refine ⟨_, B.aff.basicOpen r, hr, basic_iso B.f B.aff r, ?_, ?_⟩
  · rw [Scheme.preimage_basicOpen]
    apply chart_basic h chart
    rw [← Scheme.preimage_basicOpen]
    intro x hx
    change B.f x ∈ B.Y.basicOpen r
    rw [(B.fibre x).mpr hx]
    exact hr
  · intro x hx
    by_contra out
    exact (le (show B.f x ∈ B.Y.basicOpen r from hx)) ⟨x, out, rfl⟩

end Surfaces.Red.LinearSystem
