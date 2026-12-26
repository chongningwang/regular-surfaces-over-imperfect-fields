/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RectRows
public import Surfaces.Eff.RectIsomorphism
public import Surfaces.Eff.MVLinear

/-! # The linear product is bijective under strip vanishing -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


open scoped TensorProduct
open PairCover

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
  {p : Z ⟶ X} {q : Z ⟶ Y} {C : PairCover X} {D : PairCover Y}

omit [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))] in
theorem cocycle_tile (M : X.Modules) (N : Y.Modules) (s : Γ(M, C.both)) (t : Γ(N, D.both)) :
    C.cocycle p q M N D s t = (C.pre p).twice (coeff p q M N) (D.pre q)
      (tile M N (p := p) (q := q) (U := C.both) (V := D.both)
        ((D.pre q).left ((C.pre p).both)) ((D.pre q).right ((C.pre p).both)) s t) := by
  let E := C.pre p
  let G := D.pre q
  have eq {W : Z.Opens} (i : W ≤ p ⁻¹ᵁ C.both) (j : W ≤ q ⁻¹ᵁ D.both) :
      rect ((pullback p).obj M) ((pullback q).obj N) i j (p.pullbackSections M C.both s)
        (q.pullbackSections N D.both t) =
        tile M N (p := p) (q := q) i j s t := by
    unfold tile
    rw [p.pullbackSectionsLE_apply M C.both W i, q.pullbackSectionsLE_apply N D.both W j]
    rfl
  exact congrArg (E.twice (coeff p q M N) G) (eq (G.left E.both) (G.right E.both))

theorem GridAffine.bijective (h : GridAffine p q C D)
    (H : IsPullback p q (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    (hp : p ≫ X ↘ Spec (.of k) = Z ↘ Spec (.of k))
    (hq : q ≫ Y ↘ Spec (.of k) = Z ↘ Spec (.of k))
    (M : X.Modules) (N : Y.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    (u : Subsingleton (cohomologyOn (coeff p q M N) 2 (p ⁻¹ᵁ C.U)))
    (v : Subsingleton (cohomologyOn (coeff p q M N) 2 (p ⁻¹ᵁ C.V))) :
    Function.Bijective (C.linearProduct (k := k) p q hp hq M N D h.left h.right) := by
  let E := C.pre p
  let G := D.pre q
  let R := coeff p q M N
  let d := C.linearProduct (k := k) p q hp hq M N D h.left h.right
  have w : IsAffineOpen (G.cell E.both) := h.cell h.u
  have e : G.cell E.both = p ⁻¹ᵁ C.both ⊓ q ⁻¹ᵁ D.both := cell_eq D p q C.both
  obtain ⟨F, read⟩ := read_tile (k := k) M N C D H rfl rfl h.u h.v w e
  have ker := h.kernel (k := k) M N H F read
  have a : IsAffineOpen (E.both ⊓ G.U) := h.box h.u h.right.1
  have b : IsAffineOpen (E.both ⊓ G.V) := h.box h.u h.right.2
  have sur := E.twice_onto R G u v (G.inside_onto R a b)
  have hd : ∀ z, d (F z) = E.twice R G z := by
    intro z
    refine tile_induction M N H h.u h.v w e
      (fun x ↦ d (F x) = E.twice R G x) ?_ ?_ z
    · intro s t
      exact (congrArg d (read s t)).trans
        ((C.linearProduct_first (k := k) p q hp hq M N D h.left h.right s t).trans
          (cocycle_tile (C := C) (D := D) (p := p) (q := q) M N s t))
    · intro x y hx hy
      rw [map_add, map_add, map_add, hx, hy]
  have gen : ∀ s t, ∃ z, F z = C.first M s ⊗ₜ[k] D.first N t := by
    intro s t
    exact ⟨tile M N (p := p) (q := q) (U := C.both) (V := D.both)
      (G.left E.both) (G.right E.both) s t, read s t⟩
  have result := tensor_bijective (k := k) (C.first M) (D.first N) (C.first_surjective M h.left)
    (D.first_surjective N h.right) (E.twice R G) sur F ker d.toAddMonoidHom hd gen
  exact result

end Surfaces.Eff.ProductTrace
