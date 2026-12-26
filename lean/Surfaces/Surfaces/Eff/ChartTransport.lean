/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartRatio

/-! # Equivariance of the change of generator at a marked point -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
open Algebra.TensorProduct

namespace Surfaces.Eff.AffineTest

universe u

variable {k A R S : Type u} [Field k] [CommRing A] [Algebra k A]
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {X Y T W H : Over (Spec (.of k))} {q : Y ⟶ X} {x : T ⟶ Y} {z z' : T ⟶ SpecOver k A}

open FixedDual

variable [GrpObj H] {d : PointAction H Y} (h : FiniteTorsor d q) (M : HopfModel H)
  (I : BiIntegral k M.A) {v w : T ⟶ SpecOver k M.A} {y : T ⟶ Y}

theorem conjugate_coord (s : T ⟶ H) (x : T ⟶ Y) (a : SpecOver k R ⟶ T) :
    ∃ tau : R ⊗[k] M.A ≃ₐ[R] R ⊗[k] M.A, pull tau (form R I.form) = form R I.form ∧
      specMap (ringMap tau.toAlgHom) ≫ coord (h.chart M (d.act s x)) a =
        d.act ((base k R M.A ≫ a) ≫ s) (coord (h.chart M x) a) := by
  have := M.finite
  obtain ⟨p, hp, he⟩ := I.conjugation (M.point s) R a
  obtain ⟨tau, hg, hf⟩ := lift_preserving I.generates hp
  refine ⟨tau, hf, ?_⟩
  rw [substitution _ _ _ p.ofConv hg, coord, h.conjugation]
  exact congrArg ((h.chart M (d.act s x)).send (base k R M.A ≫ a)) he.symm

theorem value_transport (s : T ⟶ H) (C : SplitChart q x v) (D : SplitChart q y w)
    (a : SpecOver k R ⟶ T) (σ : R ⊗[k] M.A ≃ₐ[R] R ⊗[k] M.A)
    (he : d.act ((base k R M.A ≫ a) ≫ s) (coord C a) =
      specMap (ringMap σ.toAlgHom) ≫ coord D a) (e : d.act s x = y)
    {φ ψ : R ⊗[k] M.A →ₗ[R] R} (hf : Perfect φ) (hg : Perfect ψ) (fix : pull σ φ = ψ) :
    value h M I C a hg = value h M I D a hf := by
  subst y ψ
  obtain ⟨tau, htau, ec⟩ := conjugate_coord h M I s x a
  let u := transition h M C a
  let t := transition h M D a
  have em : (mark C a).comp (ringMap σ.toAlgHom) = mark D a := by
    apply coord_ext D a
    · rw [AlgHom.comp_assoc, left, mark_left, mark_left]
    · rw [← specMap_comp, Category.assoc, ← he, d.natural, ← Category.assoc, ← Category.assoc,
        base, specMap_comp, mark_left, mark_spec, mark_spec, d.natural a]
      have hi : specMap (AlgHom.id k R) = 𝟙 _ := Over.OverMorphism.ext (Spec.map_id _)
      rw [hi, Category.id_comp]
  have et : (ringMap u.toAlgHom).comp (ringMap σ.toAlgHom) =
      (ringMap tau.toAlgHom).comp (ringMap t.toAlgHom) := by
    apply coord_ext D a
    · rw [AlgHom.comp_assoc, left, left, AlgHom.comp_assoc, left, left]
    · rw [← specMap_comp, ← specMap_comp, Category.assoc, ← he, d.natural,
        ← Category.assoc, ← Category.assoc, over_base,
        Category.assoc (specMap (ringMap tau.toAlgHom))]
      rw [show specMap (ringMap t.toAlgHom) ≫ coord D a = _ from transition_spec h M D a,
        show specMap (ringMap u.toAlgHom) ≫ coord C a = _ from transition_spec h M C a, ec]
  let c := ratio h M I D a hf
  have er : (ratio h M I C a hg).val = σ c.val := by
    apply detect hg
    intro b
    obtain ⟨b, rfl⟩ := σ.surjective b
    rw [ratio_spec, ← map_mul σ, pairing, show φ (b * c.val) = _ from ratio_spec h M I D a hf b,
      show transition h M C a (σ b) = tau (t b) from DFunLike.congr_fun et b]
    exact (congrArg (fun l : R ⊗[k] M.A →ₗ[R] R ↦ l (tau (t b))) htau.symm).trans
      (pairing tau _ _)
  apply Units.ext
  change mark C a (ratio h M I C a hg).val = mark D a c.val
  rw [er]
  exact DFunLike.congr_fun em c.val

end Surfaces.Eff.AffineTest
