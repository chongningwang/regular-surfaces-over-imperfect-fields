/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BoxLocal
public import Surfaces.Eff.MVCriterion

/-! # The multiplication square for the double boundary -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


open CartesianMonoidalCategory

variable {k : Type u} [Field k] (A B : Over (Spec (.of k)))
    (C : PairCover A.left) (D : PairCover B.left)
    (K : InvertibleSheaf A.left) (L : InvertibleSheaf B.left)

/-- Evaluation on the product agrees with the two separate evaluations on every
rectangle, in particular on the common overlap used for the double boundary. -/
theorem boxCompatible : BoxCompatible A B C D K L := by
  intro P Q
  let p := (fst A B).left
  let q := (snd A B).left
  let E := C.pre p
  let F := D.pre q
  let W := (square A B C D).overlap
  have i : W ≤ p ⁻¹ᵁ C.both := F.left E.both
  have j : W ≤ q ⁻¹ᵁ D.both := F.right E.both
  obtain ⟨e, he⟩ := exterior_local p q (U := C.both) (V := D.both) i j P K Q L
    (exterior A B P Q) (exterior A B (homLine P K) (homLine Q L)) (exterior A B K L)
    (exteriorObj A B P Q) (exteriorObj A B (homLine P K) (homLine Q L))
    (exteriorObj A B K L)
  refine ⟨e, fun s t x y ↦ ?_⟩
  have h := he s t x y
  erw [p.pullbackSectionsLE_apply P.obj C.both W i x,
    q.pullbackSectionsLE_apply Q.obj D.both W j y,
    p.pullbackSectionsLE_apply K.obj C.both W i, q.pullbackSectionsLE_apply L.obj D.both W j] at h
  exact h

theorem pureTop_of_bijective (c : C.Affine) (d : D.Affine)
    (bij : DoubleBijective A B C D c d) : PureTop A B K L :=
  pureTop_of_doubleMap A B C D K L c d bij (boxCompatible A B C D K L)

/-- One pair of covers with bijective comparisons suffices for all target lines. -/
def HasDoubleComparison : Prop :=
  ∃ (C : PairCover A.left) (D : PairCover B.left) (c : C.Affine) (d : D.Affine),
    DoubleBijective A B C D c d

variable {A B}

theorem HasDoubleComparison.pureTop (h : HasDoubleComparison A B) : PureTop A B K L := by
  obtain ⟨C, D, c, d, bij⟩ := h
  exact pureTop_of_bijective A B C D K L c d bij

theorem of_doubleComparison [IsIntegral A.left] [IsIntegral B.left]
    (ha : HasAmpleLine A.left) (hb : HasAmpleLine B.left)
    (ka : TopLine 1 A K) (kb : TopLine 1 B L) (h : HasDoubleComparison A B) :
    TopLine 2 (A ⊗ B) (exterior A B K L) :=
  of_pureTop ha hb ka kb (h.pureTop K L)

end Surfaces.Eff.ProductTrace
