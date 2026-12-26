/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RectSides
public import Surfaces.Eff.DoubleKernel

/-! # Affine rectangles in the two Mayer–Vietoris rows -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


open scoped TensorProduct
open PairCover

variable {X Y Z : Scheme.{u}} {p : Z ⟶ X} {q : Z ⟶ Y} {C : PairCover X} {D : PairCover Y}

structure GridAffine (p : Z ⟶ X) (q : Z ⟶ Y) (C : PairCover X) (D : PairCover Y) : Prop where
  left : C.Affine
  right : D.Affine
  u : IsAffineOpen C.both
  v : IsAffineOpen D.both
  box : ∀ {U : X.Opens} {V : Y.Opens}, IsAffineOpen U → IsAffineOpen V →
    IsAffineOpen (p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V)

theorem cell_eq (D : PairCover Y) (p : Z ⟶ X) (q : Z ⟶ Y) (U : X.Opens) :
    (D.pre q).cell (p ⁻¹ᵁ U) = p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ D.both :=
  (inf_inf_distrib_left (p ⁻¹ᵁ U) (q ⁻¹ᵁ D.U) (q ⁻¹ᵁ D.V)).symm

namespace GridAffine

variable (h : GridAffine p q C D)
include h

theorem cell {U : X.Opens} (u : IsAffineOpen U) : IsAffineOpen ((D.pre q).cell (p ⁻¹ᵁ U)) := by
  rw [cell_eq]
  exact h.box u h.v

theorem inside (R : Z.Modules) [R.IsQuasicoherent] {U : X.Opens} (u : IsAffineOpen U) :
    Function.Surjective ((D.pre q).inside R (p ⁻¹ᵁ U)) :=
  (D.pre q).inside_onto R (h.box u h.right.1) (h.box u h.right.2)

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)}
  (M : X.Modules) (N : Y.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]

theorem kernel (H : IsPullback p q a b)
    (F : Γ(coeff p q M N, (D.pre q).cell ((C.pre p).both)) →+
      (Cohomology M 1 ⊗[k] Cohomology N 1))
    (read : ∀ s t, F (tile M N (p := p) (q := q) (U := C.both) (V := D.both)
      ((D.pre q).left ((C.pre p).both))
      ((D.pre q).right ((C.pre p).both)) s t) = C.first M s ⊗ₜ[k] D.first N t)
    (s) (hs : (C.pre p).twice (coeff p q M N) (D.pre q) s = 0) : F s = 0 := by
  let E := C.pre p
  let G := D.pre q
  refine E.twice_kernel _ G F (h.inside _ h.left.1) (h.inside _ h.left.2) ?_ ?_ s hs
  · intro W i side x
    have l := inf_le_inf (inf_le_inf_right G.U i) (inf_le_inf_right G.V i)
    rcases side with rfl | rfl
    · exact C.side_left M N D H (G.left E.both) (G.right E.both) F read
        (.inl rfl) h.left.1 h.v (h.cell h.left.1) (cell_eq D p q C.U) l x
    · exact C.side_left M N D H (G.left E.both) (G.right E.both) F read
        (.inr rfl) h.left.2 h.v (h.cell h.left.2) (cell_eq D p q C.V) l x
  · intro W i side x
    rcases side with rfl | rfl
    · exact C.side_right M N D H (G.left E.both) (G.right E.both) F read
        (.inl rfl) h.u h.right.1 (h.box h.u h.right.1) rfl i x
    · exact C.side_right M N D H (G.left E.both) (G.right E.both) F read
        (.inr rfl) h.u h.right.2 (h.box h.u h.right.2) rfl i x

end GridAffine
end Surfaces.Eff.ProductTrace
