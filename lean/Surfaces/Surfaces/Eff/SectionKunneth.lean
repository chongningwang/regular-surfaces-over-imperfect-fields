/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.SectionSum
public import Surfaces.Eff.ProductKunneth

/-! # Degree-zero Künneth for exterior line bundles -/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry Scheme.Modules
open scoped TensorProduct CategoryTheory.MonObj

namespace Surfaces.Eff.ProductTrace

universe u

variable {k : Type u} [Field k] (A B : Over (Spec (.of k)))
  (P : InvertibleSheaf A.left) (Q : InvertibleSheaf B.left)

/-- Projection formula after flat base change along the first factor. -/
def exteriorImage [IsProper B.hom] :
    P.obj ⊗ (pullback A.hom).obj ((pushforward B.hom).obj Q.obj) ≅
      (pushforward (fst A B).left).obj (exterior A B P Q).obj := by
  let f := (fst A B).left
  let g := (snd A B).left
  have sq : IsPullback g f B.hom A.hom := (IsPullback.of_hasPullback A.hom B.hom).flip
  have := isIso_pushforwardBaseChange_app sq Q.obj
  let E := (InvertibleSheaf.toFiniteLocallyFree _).obj P
  let e : ((FiniteLocallyFreeSheaf.pullback f).obj E).obj ≅
      ((InvertibleSheaf.pullback f).obj P).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E) ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj f P).symm
  exact whiskerLeftIso P.obj (asIso ((pushforwardBaseChange sq.toCommSq).app Q.obj)) ≪≫
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f E).app ((pullback g).obj Q.obj) ≪≫
    (pushforward f).mapIso ((e ⊗ᵢ eqToIso (InvertibleSheaf.pullback_obj_obj g Q).symm) ≪≫
      (InvertibleSheaf.tensorProductObjIso _ _).symm)


section
variable [IsProper B.hom]
  [A.left.Over (Spec (.of k))] [B.left.Over (Spec (.of k))]
  [(A ⊗ B).left.Over (Spec (.of k))]

/-- The degree-zero comparison uses the same coordinates on both sides. -/
def exteriorSections (wa : A.left ↘ Spec (.of k) = A.hom)
    (wb : B.left ↘ Spec (.of k) = B.hom)
    (w : (A ⊗ B).left ↘ Spec (.of k) = (A ⊗ B).hom)
    [Module.Finite k (Cohomology Q.obj 0)] :
    Γ(P.obj, ⊤) ⊗[k] Γ(Q.obj, ⊤) ≃ₗ[k] Γ((exterior A B P Q).obj, ⊤) := by
  have : IsProper (B.left ↘ Spec (.of k)) := wb.symm ▸ ‹IsProper B.hom›
  obtain ⟨I, fin, b, e⟩ := coordinates k Q.obj
  let _ := fin
  have wf : (fst A B).left ≫ A.left ↘ Spec (.of k) = (A ⊗ B).left ↘ Spec (.of k) := by
    rw [wa, w, Over.w]
  let d : (pullback (A.left ↘ Spec (.of k))).obj (SheafOfModules.free I) ≅
      (pullback A.hom).obj ((pushforward B.hom).obj Q.obj) := by
    rw [← wa, ← wb]
    exact (pullback _).mapIso e.symm
  exact (TensorProduct.congr (LinearEquiv.refl k _) b).trans
    ((sectionsFree k P.obj I).trans
      ((sectionsIso k (whiskerLeftIso P.obj d ≪≫ exteriorImage A B P Q)).trans
        (sectionsPush k _ wf _).symm))

end

open LineBundleClass in
theorem homLine_exterior (K : InvertibleSheaf A.left) (L : InvertibleSheaf B.left) :
    Nonempty ((exterior A B (homLine P K) (homLine Q L)).obj ≅
      (homLine (exterior A B P Q) (exterior A B K L)).obj) := by
  apply mk_eq_mk_iff.mp
  simp only [homLine, exterior_class, mk_tensorProduct, ← inv_mk, pullback_mul, pullback_inv]
  rw [mul_inv_rev]
  ac_rfl

end Surfaces.Eff.ProductTrace
