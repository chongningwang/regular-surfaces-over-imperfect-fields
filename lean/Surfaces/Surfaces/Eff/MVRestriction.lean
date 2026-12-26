/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DoubleCover
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens

/-! # Restriction of Mayer–Vietoris boundaries to smaller rows -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u

variable {X : Scheme.{u}} (M : X.Modules)

def cut (U V W : X.Opens) (h : W ≤ U ⊔ V) (n : ℕ) :
    cohomologyOn M n (U ⊓ V) →+ cohomologyOn M (n + 1) W :=
  (cohomologyOnRes M _ h).hom.comp (mayerVietorisδ M U V n (n + 1) rfl).hom

theorem cut_apply (U V W : X.Opens) (h : W ≤ U ⊔ V) (n : ℕ)
    (z : cohomologyOn M n (U ⊓ V)) :
    cut M U V W h n z =
      cohomologyOnRes M _ h (mayerVietorisδ M U V n (n + 1) rfl z) := rfl

private theorem same_cut {A B U V W : X.Opens} (a : A ≤ U) (b : B ≤ V)
    (ea : A = U) (eb : B = V) (h : W ≤ A ⊔ B)
    (z : cohomologyOn M 0 (U ⊓ V)) :
    cut M A B W h 0 (cohomologyOnRes M 0 (inf_le_inf a b) z) =
      cut M U V W (h.trans (sup_le_sup a b)) 0 z := by
  subst A B
  rw [cohomologyOnRes_refl]
  rfl

theorem cut_res {A B U V W T : X.Opens} (a : A ≤ U) (b : B ≤ V)
    (ea : W.ι ⁻¹ᵁ A = W.ι ⁻¹ᵁ U) (eb : W.ι ⁻¹ᵁ B = W.ι ⁻¹ᵁ V)
    (h : W ≤ A ⊔ B) (g : T ≤ U ⊔ V) (i : W ≤ T) (z : cohomologyOn M 0 (U ⊓ V)) :
    cut M A B W h 0 (cohomologyOnRes M 0 (inf_le_inf a b) z) =
      cohomologyOnRes M 1 i (cut M U V T g 0 z) := by
  apply W.cohomologyOnPullbackι_injective M 1
  have pull (n : ℕ) {P Q : X.Opens} (le : P ≤ Q) (x : cohomologyOn M n Q) :
      W.ι.cohomologyOnPullback M n P (cohomologyOnRes M n le x) =
        cohomologyOnRes _ n (W.ι.preimage_mono le) (W.ι.cohomologyOnPullback M n Q x) := by
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.cohomologyOnRes_comp_cohomologyOnPullback]
    rfl
  simp only [cut_apply, Scheme.Opens.cohomologyOnPullbackι_apply, cohomologyOnRes_comp_apply,
    pull, Scheme.Hom.cohomologyOnPullback_mayerVietorisδ]
  erw [cohomologyOnRes_comp_apply _ 1 W.ι_preimage_self.ge (W.ι.preimage_mono h),
    cohomologyOnRes_comp_apply _ 1 W.ι_preimage_self.ge (W.ι.preimage_mono (i.trans g))]
  exact same_cut _ (W.ι.preimage_mono a) (W.ι.preimage_mono b) ea eb
    (W.ι_preimage_self.ge.trans (W.ι.preimage_mono h)) (W.ι.cohomologyOnPullback M 0 (U ⊓ V) z)

theorem cut_kill (U V W : X.Opens) (h : W ≤ U ⊔ V) (n : ℕ)
    (s : cohomologyOn M n U) (t : cohomologyOn M n V) :
    cut M U V W h n (cohomologyOnRes M n inf_le_left s -
      cohomologyOnRes M n inf_le_right t) = 0 := by
  rw [← mayerVietorisFromProdLinear_apply M U V n (s, t), cut_apply, ← mayerVietorisδLinear_apply,
    (exact_mayerVietorisFromProdLinear_mayerVietorisδLinear M U V n).apply_apply_eq_zero, map_zero]

end Surfaces.Eff.ProductTrace
