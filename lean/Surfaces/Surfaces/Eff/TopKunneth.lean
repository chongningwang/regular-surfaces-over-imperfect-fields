/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.SectionKunneth

/-! # Product duality from a compatible top-degree comparison -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open scoped TensorProduct

namespace Surfaces.Eff.ProductTrace

universe u

variable {k : Type u} [Field k] (A B : Over (Spec (.of k)))
  (K : InvertibleSheaf A.left) (L : InvertibleSheaf B.left)
  (hb : HasAmpleLine B.left) (pb : IsProper B.hom)

/-- The change of line identifying the two descriptions of exterior Hom. -/
abbrev HomIdentification (P : InvertibleSheaf A.left) (Q : InvertibleSheaf B.left) :=
  (exterior A B (homLine P K) (homLine Q L)).obj ≅
    (homLine (exterior A B P Q) (exterior A B K L)).obj

/-- Degree zero for the Hom lines, with an explicit choice of identification
so that the top comparison can use the same convention. -/
def degreeZero (P : InvertibleSheaf A.left) (Q : InvertibleSheaf B.left)
    (e : HomIdentification A B K L P Q) :
    let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
    let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
    Γ((homLine P K).obj, ⊤) ⊗[k] Γ((homLine Q L).obj, ⊤) ≃ₗ[k]
      Γ((homLine (exterior A B P Q) (exterior A B K L)).obj, ⊤) := by
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
  have : IsProper (B.left ↘ Spec (.of k)) := pb
  have := hb.finite (k := k) (homLine Q L).obj 0
  exact (exteriorSections A B (homLine P K) (homLine Q L) rfl rfl rfl).trans
    (sectionsIso k e)

/-- No section-space equivalences are assumed. The compatibility square allows
an identification of the Hom lines for each pair of test bundles. -/
@[expose] def TopComparison : Prop :=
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
          (degreeZero A B K L hb pb P Q e (s ⊗ₜ[k] t))) 2 (top P Q (x ⊗ₜ[k] y)) =
      top K L ((cohomologyMapBaseLinear k A.left (sectionMap P K s) 1 x) ⊗ₜ[k]
        (cohomologyMapBaseLinear k B.left (sectionMap Q L t) 1 y))

variable {A B K L hb pb}

theorem TopComparison.comparison (h : TopComparison A B K L hb pb) : Comparison A B K L := by
  obtain ⟨top, natural⟩ := h
  choose e he using natural
  exact ⟨⟨top, fun P Q ↦ degreeZero A B K L hb pb P Q (e P Q), he⟩⟩

theorem of_topComparison [IsIntegral A.left] [IsIntegral B.left]
    (ha : HasAmpleLine A.left) (ka : TopLine 1 A K) (kb : TopLine 1 B L)
    (h : TopComparison A B K L hb pb) :
    TopLine 2 (A ⊗ B) (exterior A B K L) :=
  of_kunneth ha hb ka kb h.comparison

end Surfaces.Eff.ProductTrace
