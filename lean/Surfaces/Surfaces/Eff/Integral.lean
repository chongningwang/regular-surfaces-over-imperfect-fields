/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.HopfTrace
public import TauCeti.Algebra.HopfAlgebra.Frobenius
public import TauCeti.Algebra.HopfAlgebra.Integral.Sweedler
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.LinearlyReductive
public import TauCeti.CategoryTheory.Monoidal.Mon

/-! # A bi-invariant generator of the linear dual

For commutative groups we use a nonzero cointegral. The étale case
uses the unnormalized trace, which works even when the group order
vanishes in the field. Linear reductivity gives a normalized integral.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open scoped TensorProduct
open TauCeti.HopfAlgebra

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
open TauCeti

/-- A functional which generates the dual as an A-module and is invariant
under both translations. No normalization is required. -/
structure BiIntegral (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] where
  form : A →ₗ[k] k
  generates : form.IsFrobeniusFunctional
  left : form.IsLeftInvariantIntegral
  right : form.IsRightInvariantIntegral

theorem left_of_right [Coalgebra.IsCocomm k A] {f : A →ₗ[k] k}
    (h : f.IsRightInvariantIntegral) : f.IsLeftInvariantIntegral := by
  have swap (z : A ⊗[k] A) :
      TensorProduct.rid k A (f.lTensor A (TensorProduct.comm k A A z)) =
        TensorProduct.lid k A (f.rTensor A z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp
  rw [LinearMap.isLeftInvariantIntegral_iff]
  intro x
  rw [← Coalgebra.comm_comul k x, swap]
  exact LinearMap.isRightInvariantIntegral_iff.mp h x

theorem biIntegral [Module.Finite k A] (cases : Coalgebra.IsCocomm k A ∨ Algebra.Etale k A ∨
    TauCeti.Coalgebra.IsLinearlyReductive.{u, u, u} k A) : Nonempty (BiIntegral k A) := by
  rcases cases with h | h | h
  · obtain ⟨f, hf, ne⟩ := exists_isRightCointegral_ne_zero k A
    have r := LinearMap.isRightInvariantIntegral_iff_isRightCointegral.mpr hf
    exact ⟨f, r.isFrobeniusFunctional ne, left_of_right r, r⟩
  · exact ⟨Algebra.trace k A, HopfTrace.left.isFrobeniusFunctional HopfTrace.ne_zero,
      HopfTrace.left, HopfTrace.right⟩
  · obtain ⟨f, ⟨l, r, one⟩, -⟩ :=
      h.existsUnique_isLeftInvariantIntegral_and_isRightInvariantIntegral_and_map_one
    exact ⟨f, l.isFrobeniusFunctional (by intro eq; simp [eq] at one), l, r⟩

variable {H : Over (Spec (.of k))} [GrpObj H] [IsFinite H.hom]

/-- The alternatives in the character descent lemma. -/
@[expose] def CharacterCases (H : Over (Spec (.of k))) [GrpObj H] [IsFinite H.hom] : Prop :=
  IsCommMonObj H ∨ Etale H.hom ∨ linearlyReductiveAffineGroupSchemeProperty k
    ⟨Grp.mk H, (affineGroupSchemeProperty_iff _).mpr (isAffine_of_isAffineHom H.hom)⟩

theorem HopfModel.integral (M : HopfModel H) (c : CharacterCases H) :
    Nonempty (BiIntegral k M.A) := by
  have := M.finite
  have i : (hopfSpec (.of k)).obj (.op M.A) ≅ Grp.mk H := by
    rw [hopfSpec_obj_eq_asOver]
    exact M.iso
  apply biIntegral
  rcases c with comm | et | lr
  · exact Or.inl ((isCocomm_iff_isCommMonObj_hopfSpec k M.A).mpr
      (isCommMonObj_of_grp_iso i.symm comm))
  · right
    left
    let j : (Spec (.of M.A)).asOver (Spec (.of k)) ≅ H := (Grp.forget _).mapIso M.iso
    have t : Etale ((Spec (.of M.A)).asOver (Spec (.of k))).hom := by
      rw [← Over.w j.hom]
      infer_instance
    exact RingHom.etale_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @Etale)
        (φ := CommRingCat.ofHom (algebraMap k M.A))).mp t)
  · right
    right
    apply (linearlyReductiveAffineGroupSchemeProperty_hopfSpec_iff k M.A).mp
    refine (linearlyReductiveAffineGroupSchemeProperty k).prop_of_iso ?_ lr
    exact (affineGroupSchemeProperty (.of k)).ι.preimageIso i.symm

end Surfaces.Eff
