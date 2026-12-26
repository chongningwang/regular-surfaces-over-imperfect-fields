/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.ExteriorPairing
public import Surfaces.Eff.ExteriorTest

/-! # Product traces from the two extreme degrees of the Künneth formula -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory
open scoped TensorProduct

namespace Surfaces.Eff.ProductTrace

universe u

section

variable (k : Type u) [Field k] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
  (box : InvertibleSheaf X → InvertibleSheaf Y → InvertibleSheaf Z)
  (K : InvertibleSheaf X) (L : InvertibleSheaf Y)

/-- Only the top-degree and degree-zero isomorphisms are used. The square
expresses naturality for multiplication by a pair of sections. -/
structure Kunneth where
  top (P : InvertibleSheaf X) (Q : InvertibleSheaf Y) :
    Cohomology P.obj 1 ⊗[k] Cohomology Q.obj 1 ≃ₗ[k] Cohomology (box P Q).obj 2
  sections (P : InvertibleSheaf X) (Q : InvertibleSheaf Y) :
    Γ((homLine P K).obj, ⊤) ⊗[k] Γ((homLine Q L).obj, ⊤) ≃ₗ[k]
      Γ((homLine (box P Q) (box K L)).obj, ⊤)
  natural (P : InvertibleSheaf X) (Q : InvertibleSheaf Y)
    (s : Γ((homLine P K).obj, ⊤)) (t : Γ((homLine Q L).obj, ⊤))
    (x : Cohomology P.obj 1) (y : Cohomology Q.obj 1) :
    cohomologyMapBaseLinear k Z (sectionMap _ _ (sections P Q (s ⊗ₜ[k] t))) 2
      (top P Q (x ⊗ₜ[k] y)) =
    top K L ((cohomologyMapBaseLinear k X (sectionMap P K s) 1 x) ⊗ₜ[k]
      (cohomologyMapBaseLinear k Y (sectionMap Q L t) 1 y))

variable {k box K L}

theorem Kunneth.perfect (h : Kunneth k box K L)
    (p : Module.Dual k (Cohomology K.obj 1)) (q : Module.Dual k (Cohomology L.obj 1))
    (P : InvertibleSheaf X) (Q : InvertibleSheaf Y)
    [FiniteDimensional k (Cohomology P.obj 1)] [FiniteDimensional k (Cohomology Q.obj 1)]
    (hp : Function.Bijective (pairing P K p)) (hq : Function.Bijective (pairing Q L q)) :
    Function.Bijective (pairing (box P Q) (box K L) (tensorTrace p q (h.top K L))) := by
  refine perfect_tensor _ _ _ hp hq (h.top P Q) (h.sections P Q) ?_
  intro s t x y
  rw [pairing_apply, h.natural, tensorTrace_apply, pairing_apply, pairing_apply]

end

variable {k : Type u} [Field k] (A B : Over (Spec (.of k)))
  (K : InvertibleSheaf A.left) (L : InvertibleSheaf B.left)

@[expose] def Comparison : Prop :=
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
  Nonempty (Kunneth k (exterior A B) K L)

variable {A B K L}

/-- Duality on the factors and natural Künneth comparisons supply the
exterior dualizing line, even when the product is nonreduced. -/
theorem of_kunneth [IsIntegral A.left] [IsIntegral B.left]
    (ha : HasAmpleLine A.left) (hb : HasAmpleLine B.left)
    (ka : TopLine 1 A K) (kb : TopLine 1 B L) (c : Comparison A B K L) :
    TopLine 2 (A ⊗ B) (exterior A B K L) := by
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
  have : IsProper (A.left ↘ Spec (.of k)) := ka.1
  have : IsProper (B.left ↘ Spec (.of k)) := kb.1
  obtain ⟨h⟩ := c
  obtain ⟨p, hp⟩ := ka.2.2
  obtain ⟨q, hq⟩ := kb.2.2
  apply of_exterior ha hb ka kb
  refine ⟨tensorTrace p q (h.top K L), fun P Q ↦ ?_⟩
  have := ha.finite (k := k) P.obj 1
  have := hb.finite (k := k) Q.obj 1
  exact (perfect_iff _ _ _).mp (h.perfect p q P Q
    ((perfect_iff P K p).mpr (hp _ inferInstance)) ((perfect_iff Q L q).mpr (hq _ inferInstance)))

end Surfaces.Eff.ProductTrace
