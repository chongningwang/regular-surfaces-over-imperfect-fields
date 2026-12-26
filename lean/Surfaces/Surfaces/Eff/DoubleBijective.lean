/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DoubleReduction
public import Surfaces.Eff.BoxCompatible

/-! # Bijectivity of the degree-two exterior product -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


open CartesianMonoidalCategory

variable {k : Type u} [Field k] (A B : Over (Spec (.of k)))

set_option maxHeartbeats 800000 in
-- Comparing the pullback and Cartesian product presentations of the same maps is expensive.
theorem doubleBijective [IsProper A.hom] [IsProper B.hom]
    (C : PairCover A.left) (D : PairCover B.left) (c : C.Affine) (d : D.Affine) :
    DoubleBijective A B C D c d := by
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
  have := Scheme.IsSeparated.of_isSeparated A.hom
  have := Scheme.IsSeparated.of_isSeparated B.hom
  have h : GridAffine (fst A B).left (snd A B).left C D :=
    ⟨c, d, c.1.inf c.2, d.1.inf d.2, fun hu hv ↦ affine_rectangle A.hom B.hom hu hv⟩
  intro P Q
  let R := PairCover.coeff (fst A B).left (snd A B).left P.obj Q.obj
  have bij := h.bijective (k := k) (IsPullback.of_hasPullback A.hom B.hom)
    (Over.w (fst A B)) (Over.w (snd A B)) P.obj Q.obj
    (strip A B R c.1 d.1 d.2 D.cover 0) (strip A B R c.2 d.1 d.2 D.cover 0)
  let e := exteriorObj A B P Q
  have eq : ⇑(cohomologyBaseLinearEquivOfIso k e 2) =
      ⇑(cohomologyMapBaseLinear k (A ⊗ B).left e.hom 2) := by
    funext x
    rw [cohomologyBaseLinearEquivOfIso_apply]
  have iso := (cohomologyBaseLinearEquivOfIso k e 2).bijective
  rw [eq] at iso
  exact iso.comp bij

variable {A B} [IsIntegral A.left] [IsIntegral B.left]
  {K : InvertibleSheaf A.left} {L : InvertibleSheaf B.left}

theorem hasDoubleComparison (ha : HasAmpleLine A.left) (hb : HasAmpleLine B.left)
    (ka : TopLine 1 A K) (kb : TopLine 1 B L) : HasDoubleComparison A B := by
  have : IsProper A.hom := ka.1
  have : IsProper B.hom := kb.1
  obtain ⟨C, c⟩ := affine_pair A K ha ka
  obtain ⟨D, d⟩ := affine_pair B L hb kb
  exact ⟨C, D, c, d, doubleBijective A B C D c d⟩

theorem of_ample (ha : HasAmpleLine A.left) (hb : HasAmpleLine B.left)
    (ka : TopLine 1 A K) (kb : TopLine 1 B L) :
    TopLine 2 (A ⊗ B) (exterior A B K L) :=
  of_doubleComparison K L ha hb ka kb (hasDoubleComparison ha hb ka kb)

end Surfaces.Eff.ProductTrace
