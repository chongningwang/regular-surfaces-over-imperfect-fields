/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.ReadProduct
public import Surfaces.Eff.GapSpan
public import Surfaces.Eff.ProductGrid
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens

/-! # Generation by the gap class over an affine open -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

namespace LocalBoundary

variable {X Y : Scheme.{u}}




variable {k : Type u} [Field k] (D : Binary k)
  {F : Scheme.{u}} (f : Y ⟶ F) (g : Y ⟶ D.curve) (a : F ⟶ Spec (.of k))
  (sq : IsPullback f g a (D.curve ↘ Spec (.of k)))

include sq in
theorem inner_span (U : F.Opens) (hu : IsAffineOpen U)
    (A B : Y.Opens) (e : f ⁻¹ᵁ U ≤ A ⊔ B) (l : A ⊓ B ≤ f ⁻¹ᵁ U)
    (r : A ⊓ B ≤ g ⁻¹ᵁ D.both)
    (i : A = f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ (D.ι 0).opensRange)
    (j : B = f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ (D.ι 1).opensRange)
    (z : cohomologyOn (𝟙_ Y.Modules) 1 (f ⁻¹ᵁ U)) :
    ∃ b : Γ(F, U), delta A B (f ⁻¹ᵁ U) e
      (f.appLE U _ l b * g.appLE _ _ r D.gapFunction) = z := by
  let W := f ⁻¹ᵁ U
  have := D.proper
  have := QuasiCompact.compactSpace_of_compactSpace (D.curve ↘ Spec (.of k))
  have := quasiSeparatedSpace_of_quasiSeparated (D.curve ↘ Spec (.of k))
  obtain ⟨b, hb⟩ := affine_span f g a sq U hu _ (gap_span D) (read W.ι W W.ι_preimage_self.ge z)
  refine ⟨b, read_injective W ?_⟩
  have aux (L : D.curve.Opens) : W.ι ⁻¹ᵁ (W ⊓ g ⁻¹ᵁ L) = (W.ι ≫ g) ⁻¹ᵁ L := by
    change W.ι ⁻¹ᵁ W ⊓ W.ι ⁻¹ᵁ (g ⁻¹ᵁ L) = _
    rw [W.ι_preimage_self, inf_eq_right.mpr le_top, Scheme.Hom.comp_preimage]
  have c := read_product g _ _ W A B e l r (i.symm ▸ aux _) (j.symm ▸ aux _)
    D.two_charts.ge (f.app U b) D.gapFunction
  rw [read_top] at c
  exact c.trans hb

end LocalBoundary

end Surfaces.Eff
