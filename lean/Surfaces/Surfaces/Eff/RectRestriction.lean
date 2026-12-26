/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RectLift

/-! # Restrictions of products of local sections -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


variable {X Y Z : Scheme.{u}} {p : Z ⟶ X} {q : Z ⟶ Y} (M : X.Modules) (N : Y.Modules)
  {U U' : X.Opens} {V V' : Y.Opens} {W W' : Z.Opens}

theorem tile_res (i : W ≤ p ⁻¹ᵁ U) (j : W ≤ q ⁻¹ᵁ V) (l : W' ≤ W)
    (s : Γ(M, U)) (t : Γ(N, V)) :
    restrict (PairCover.coeff p q M N) l (tile M N i j s t) =
      tile M N (p := p) (q := q) (l.trans i) (l.trans j) s t := by
  have h {A : X.Opens} (r : W ≤ p ⁻¹ᵁ A) (x : Γ(M, A)) :
      p.pullbackSectionsLE M A W r x = restrict ((pullback p).obj M) r (p.pullbackSections M A x) :=
    p.pullbackSectionsLE_apply M A W r x
  unfold tile
  rw [h, q.pullbackSectionsLE_apply N V W j, p.pullbackSectionsLE_apply M U W',
    q.pullbackSectionsLE_apply N V W']
  exact rect_res ((pullback p).obj M) ((pullback q).obj N) l i j
    (p.pullbackSections M U s) (q.pullbackSections N V t)

theorem tile_left (i : W ≤ p ⁻¹ᵁ U) (j : W ≤ q ⁻¹ᵁ V)
    (l : U ≤ U') (s : Γ(M, U')) (t : Γ(N, V)) :
    tile M N i j (restrict M l s) t =
      tile M N (p := p) (q := q) (i.trans (p.preimage_mono l)) j s t := by
  unfold tile
  exact congrArg (tmulRight _ _) (p.pullbackSectionsLE_map M U' W
    (i.trans (p.preimage_mono l)) (homOfLE l) i s)

theorem tile_right (i : W ≤ p ⁻¹ᵁ U) (j : W ≤ q ⁻¹ᵁ V)
    (l : V ≤ V') (s : Γ(M, U)) (t : Γ(N, V')) :
    tile M N i j s (restrict N l t) =
      tile M N (p := p) (q := q) i (j.trans (q.preimage_mono l)) s t := by
  unfold tile
  exact congrArg (fun y ↦ tmulRight ((pullback p).obj M) y (p.pullbackSectionsLE M U W i s))
    (q.pullbackSectionsLE_map N V' W (j.trans (q.preimage_mono l)) (homOfLE l) j t)

theorem PairCover.first_res (C : PairCover X) (i : C.both ≤ U)
    (side : U = C.U ∨ U = C.V) (s : Γ(M, U)) : C.first M (restrict M i s) = 0 := by
  have kill (x : Γ(M, C.U)) (y : Γ(M, C.V)) :
      C.first M (restrict M inf_le_left x - restrict M inf_le_right y) = 0 :=
    (congrArg (cohomologyOnTopIso M 1).hom
      (localClass_kill M C.U C.V ⊤ C.cover.ge x y)).trans (map_zero _)
  rcases side with rfl | rfl
  · simpa only [map_zero, sub_zero] using kill s 0
  · simpa only [map_zero, zero_sub, map_neg, neg_eq_zero] using kill 0 s

end Surfaces.Eff.ProductTrace
