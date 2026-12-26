/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.SectionTest
import OrderFive.Descent
import OrderFive.TopNonzero

/-! # Top duality on the covering surface and its finite descent -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry.LineBundleClass Surfaces.Red
open Red61 Red61.Fields Red61.Contraction Eff SurfaceLib.Canonical

namespace Surfaces.Eff.OrderFive

noncomputable section

private local instance : S.Over (Spec (.of ell)) := ⟨sToBase⟩
private local instance : Y.Over (Spec (.of ell)) := ⟨yToBase⟩

theorem sDuality_iff_ranks : SDuality ↔ SRanks := by
  obtain ⟨e⟩ := mk_eq_one_iff.mp (mk_trivial (X := S))
  refine Iff.trans ?_ (trivial_iff_ranks regularS)
  exact ⟨fun h ↦ (show DualizingAt ell S 2 (𝟙_ S.Modules) from h).iso e,
    fun h ↦ (show DualizingAt ell S 2 (InvertibleSheaf.trivial S).obj from h).iso e.symm⟩

theorem sDuality_iff_sections (T : Triple S) : SDuality ↔ SectionTest T :=
  sDuality_iff_ranks.trans (sectionTest_iff T).symm

theorem sDuality_iff_top :
    SDuality ↔ Nonempty (TopDuality ell sToBase 2 (structureSheafModule S)) := by
  refine Iff.trans ?_ (trace_iff (k := ell) (𝟙_ S.Modules) 2).symm
  exact ⟨fun h ↦ ⟨inferInstance, h⟩, And.right⟩

theorem line_of_sections {T : Triple S} (test : SectionTest T) :
    ∃ W : InvertibleSheaf Y, IsCanonical ell Y W :=
  line ((sDuality_iff_sections T).mpr test)

theorem of_sections {T : Triple S} (test : SectionTest T)
    (cmp : ∀ W : InvertibleSheaf Y, IsCanonical ell Y W → Nonempty (yOmega ≅ W.obj)) :
    YDuality :=
  of_comparison ((sDuality_iff_sections T).mpr test) cmp

/-- The four-chart calculation transported to the trivial line bundle. -/
theorem s_top_nonzero : Nontrivial (Cohomology (InvertibleSheaf.trivial S).obj 2) := by
  have := Residue.top_nonzero
  obtain ⟨e⟩ := mk_eq_one_iff.mp (mk_trivial (X := S))
  exact (cohomologyBaseLinearEquivOfIso ell e 2).symm.injective.nontrivial

theorem noncoboundary (T : Triple S) :
    ∃ s, ¬ T.Coboundary (InvertibleSheaf.trivial S).obj s := by
  have := Scheme.IsSeparated.of_isSeparated sToBase
  exact (T.nonzero_iff _).mp s_top_nonzero

/-- The lower bound holds for every line on the covering surface. -/
theorem s_lower (P : InvertibleSheaf S) :
    Module.finrank ell (Cohomology P.obj 0) ≤ Module.finrank ell (Cohomology P.dual.obj 2) := by
  let W := InvertibleSheaf.trivial S
  have := s_top_nonzero
  have := regularS.coherent_finite W.obj 2
  have : Nontrivial (Module.Dual ell (Cohomology W.obj 2)) :=
    Module.finrank_pos_iff.mp (by rw [Subspace.dual_finrank_eq]; exact Module.finrank_pos)
  obtain ⟨tr, ne⟩ := exists_ne (0 : Module.Dual ell (Cohomology W.obj 2))
  exact sections_le regularS _ _ W tr ne (by
    rw [← inv_mk, inv_mul_cancel, show mk W = 1 from mk_trivial])

/-- The only remaining numerical condition for top duality upstairs. -/
def UpperBound : Prop :=
  ∃ P : InvertibleSheaf S,
    (∀ x : S, ∃ s : Γ(P.obj, ⊤), x ∈ P.obj.nonvanishingLocus s ∧
      IsAffineOpen (P.obj.nonvanishingLocus s)) ∧
    ∀ b : ℕ, ∃ i ≥ b,
      Module.finrank ell (Cohomology (Ample.power P i).dual.obj 2) ≤
        Module.finrank ell (Cohomology (Ample.power P i).obj 0)

theorem sDuality_iff_upper : SDuality ↔ UpperBound :=
  sDuality_iff_ranks.trans ⟨And.right, fun h ↦ ⟨s_top_nonzero, h⟩⟩

theorem line_of_upper (h : UpperBound) :
    ∃ W : InvertibleSheaf Y, IsCanonical ell Y W :=
  line (sDuality_iff_upper.mpr h)

end
end Surfaces.Eff.OrderFive
