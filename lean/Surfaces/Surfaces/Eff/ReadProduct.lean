/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.AffineSpan
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens

/-! # Reading a product of two functions on the inner overlap -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

namespace LocalBoundary

variable {X Y : Scheme.{u}}



theorem read_product (g : Y ⟶ X) (U V : X.Opens) (W A B : Y.Opens)
    (e : W ≤ A ⊔ B) (l : A ⊓ B ≤ W) (r : A ⊓ B ≤ g ⁻¹ᵁ (U ⊓ V))
    (i : W.ι ⁻¹ᵁ A = (W.ι ≫ g) ⁻¹ᵁ U) (j : W.ι ⁻¹ᵁ B = (W.ι ≫ g) ⁻¹ᵁ V)
    (h : ⊤ ≤ U ⊔ V) (b : Γ(Y, W)) (s : Γ(X, U ⊓ V)) :
    read W.ι W W.ι_preimage_self.ge (delta A B W e
      (Y.presheaf.map (homOfLE l).op b * g.appLE _ _ r s)) =
      W.topIso.inv b • read (W.ι ≫ g) ⊤ le_rfl (delta U V ⊤ h s) := by
  erw [read_delta, read_delta (W.ι ≫ g) U V ⊤ h le_rfl s, map_mul]
  have a : W.ι.app (A ⊓ B) (Y.presheaf.map (homOfLE l).op b) =
      W.toScheme.presheaf.map (W.ι ⁻¹ᵁ (A ⊓ B)).leTop.op (W.topIso.inv b) := by
    have ee : W.topIso.inv = W.ι.appLE W ⊤ W.ι_preimage_self.ge := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      rfl
    rw [ee, Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
      ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have d : W.ι.app (A ⊓ B) (g.appLE _ _ r s) =
      (W.ι ≫ g).appLE (U ⊓ V) (W.ι ⁻¹ᵁ (A ⊓ B)) (W.ι.preimage_mono r) s := by
    rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  erw [a, d, whole_mul (W.ι ⁻¹ᵁ A) (W.ι ⁻¹ᵁ B)]
  apply congrArg (W.topIso.inv b • ·)
  have aux (L M : W.toScheme.Opens) (eL : L = (W.ι ≫ g) ⁻¹ᵁ U)
      (eM : M = (W.ι ≫ g) ⁻¹ᵁ V) (t : ⊤ ≤ L ⊔ M)
      (u : L ⊓ M ≤ (W.ι ≫ g) ⁻¹ᵁ (U ⊓ V)) :
      whole L M t ((W.ι ≫ g).appLE _ _ u s) =
        whole ((W.ι ≫ g) ⁻¹ᵁ U) ((W.ι ≫ g) ⁻¹ᵁ V)
          ((W.ι ≫ g).preimage_mono h) ((W.ι ≫ g).app _ s) := by
    subst L M
    rw [Scheme.Hom.app_eq_appLE]
    rfl
  exact aux _ _ i j _ _

end LocalBoundary

end Surfaces.Eff
