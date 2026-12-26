/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BoxPullback

/-! # Pairing two exterior products by their factor evaluations -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


variable {X : Scheme.{u}} {M N P Q R S T V W : X.Modules}
  (a : M ⊗ N ≅ T) (b : P ⊗ Q ≅ V) (c : R ⊗ S ≅ W)
  (f : M ⊗ P ≅ R) (g : N ⊗ Q ≅ S)

/-- Reassociate the two products so that each section is next to its argument. -/
def exchange : T ⊗ V ≅ W :=
  (a.symm ⊗ᵢ b.symm) ≪≫ (⟨tensorμ M N P Q, tensorδ M N P Q,
    tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩ : (M ⊗ N) ⊗ P ⊗ Q ≅ (M ⊗ P) ⊗ N ⊗ Q) ≪≫
    (f ⊗ᵢ g) ≪≫ c

theorem exchange_app {U : X.Opens} (x : Γ(M, U)) (y : Γ(N, U)) (s : Γ(P, U)) (t : Γ(Q, U)) :
    (exchange a b c f g).hom.app U
      (tmulRight T (b.hom.app U (tmulRight P t s)) (a.hom.app U (tmulRight M y x))) =
    c.hom.app U (tmulRight R (g.hom.app U (tmulRight N t y))
      (f.hom.app U (tmulRight M s x))) := by
  simp only [exchange, Iso.trans_hom, tensorIso_hom, Iso.symm_hom,
    Hom.comp_app, ConcreteCategory.comp_apply]
  rw [tensor_app, app_inv, app_inv, swap_app, tensor_app]

end Surfaces.Eff.ProductTrace
