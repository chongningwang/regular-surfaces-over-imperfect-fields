/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.TopKunneth
public import Surfaces.Eff.PureComparison

/-! # Product duality from naturality on products of sections -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open scoped TensorProduct

namespace Surfaces.Eff.ProductTrace

universe u

variable {k : Type u} [Field k] (A B : Over (Spec (.of k)))
  (K : InvertibleSheaf A.left) (L : InvertibleSheaf B.left)

/-- The multiplication square uses actual products of pulled-back sections. -/
@[expose] def PureTop : Prop :=
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
  ∃ top : ∀ (P : InvertibleSheaf A.left) (Q : InvertibleSheaf B.left),
      Cohomology P.obj 1 ⊗[k] Cohomology Q.obj 1 ≃ₗ[k] Cohomology (exterior A B P Q).obj 2,
    ∀ P Q, ∃ e : HomIdentification A B K L P Q,
      ∀ (s : Γ((homLine P K).obj, ⊤)) (t : Γ((homLine Q L).obj, ⊤))
        (x : Cohomology P.obj 1) (y : Cohomology Q.obj 1),
      cohomologyMapBaseLinear k (A ⊗ B).left
        (sectionMap (exterior A B P Q) (exterior A B K L)
          (e.hom.app ⊤ (pureSection A B (homLine P K) (homLine Q L) s t))) 2 (top P Q (x ⊗ₜ[k] y)) =
      top K L ((cohomologyMapBaseLinear k A.left (sectionMap P K s) 1 x) ⊗ₜ[k]
        (cohomologyMapBaseLinear k B.left (sectionMap Q L t) 1 y))

variable {A B K L}

theorem PureTop.comparison (h : PureTop A B K L)
    (ha : HasAmpleLine A.left) (hb : HasAmpleLine B.left)
    (pa : IsProper A.hom) (pb : IsProper B.hom) : Comparison A B K L := by
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
  have : IsProper (A.left ↘ Spec (.of k)) := pa
  have : IsProper (B.left ↘ Spec (.of k)) := pb
  have fa (P : InvertibleSheaf A.left) : Module.Finite k (Cohomology P.obj 0) :=
    ha.finite P.obj 0
  have fb (Q : InvertibleSheaf B.left) : Module.Finite k (Cohomology Q.obj 0) :=
    hb.finite Q.obj 0
  obtain ⟨top, natural⟩ := h
  choose e he using natural
  refine ⟨⟨top, fun P Q ↦ (pureComparison A B (homLine P K) (homLine Q L)
    rfl rfl rfl).trans (onSections (k := k) (e P Q)), ?_⟩⟩
  intro P Q s t x y
  let eval := fun u : Γ((exterior A B (homLine P K) (homLine Q L)).obj, ⊤) ↦
    cohomologyMapBaseLinear k (A ⊗ B).left
      (sectionMap (exterior A B P Q) (exterior A B K L) ((e P Q).hom.app ⊤ u)) 2
      (top P Q (x ⊗ₜ[k] y))
  exact (congrArg eval (pureComparison_tmul A B (homLine P K) (homLine Q L)
    rfl rfl rfl s t)).trans (he P Q s t x y)

theorem of_pureTop [IsIntegral A.left] [IsIntegral B.left]
    (ha : HasAmpleLine A.left) (hb : HasAmpleLine B.left)
    (ka : TopLine 1 A K) (kb : TopLine 1 B L) (h : PureTop A B K L) :
    TopLine 2 (A ⊗ B) (exterior A B K L) :=
  of_kunneth ha hb ka kb (h.comparison ha hb ka.1 kb.1)

end Surfaces.Eff.ProductTrace
