/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MVExterior
public import Surfaces.Eff.PureTop

/-! # Product duality from the double boundary and a local multiplication identity -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


open scoped TensorProduct

variable {k : Type u} [Field k] (A B : Over (Spec (.of k)))
    (C : PairCover A.left) (D : PairCover B.left)
    (K : InvertibleSheaf A.left) (L : InvertibleSheaf B.left)

/-- The geometric covers used in the double boundary exist on the curves of PD1. -/
theorem affine_pair [IsIntegral A.left] (amp : HasAmpleLine A.left) (h : TopLine 1 A K) :
    ∃ C : PairCover A.left, C.Affine := by
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have : IsProper (A.left ↘ Spec (.of k)) := h.1
  obtain ⟨U, V, hu, hv, e⟩ := amp.two_opens (k := k) h.2.1
  exact ⟨⟨U, V, e⟩, hu, hv⟩

/-- Compatibility is tested on sections on the common rectangle, before either boundary. -/
def BoxCompatible : Prop :=
  ∀ (P : InvertibleSheaf A.left) (Q : InvertibleSheaf B.left),
    ∃ e : HomIdentification A B K L P Q,
      ∀ (s : Γ((homLine P K).obj, ⊤)) (t : Γ((homLine Q L).obj, ⊤))
        (u : Γ(P.obj, C.both)) (v : Γ(Q.obj, D.both)),
      (sectionMap (exterior A B P Q) (exterior A B K L)
        (e.hom.app ⊤ (pureSection A B (homLine P K) (homLine Q L) s t))).app
          (square A B C D).overlap (boxSection A B C D P Q u v) =
        boxSection A B C D K L ((sectionMap P K s).app C.both u) ((sectionMap Q L t).app D.both v)

def DoubleBijective (c : C.Affine) (d : D.Affine) : Prop :=
  ∀ (P : InvertibleSheaf A.left) (Q : InvertibleSheaf B.left),
    Function.Bijective (doubleMap A B C D P Q c d)

theorem pureTop_of_doubleMap (c : C.Affine) (d : D.Affine)
    (bij : DoubleBijective A B C D c d) (compat : BoxCompatible A B C D K L) :
    PureTop A B K L := by
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
  refine ⟨fun P Q ↦ LinearEquiv.ofBijective (doubleMap A B C D P Q c d) (bij P Q), ?_⟩
  intro P Q
  obtain ⟨e, he⟩ := compat P Q
  exact ⟨e, fun s t x y ↦ doubleMap_natural A B C D P Q c d K L
    (sectionMap P K s) (sectionMap Q L t)
    (sectionMap (exterior A B P Q) (exterior A B K L)
      (e.hom.app ⊤ (pureSection A B (homLine P K) (homLine Q L) s t))) (he s t) x y⟩

end Surfaces.Eff.ProductTrace
