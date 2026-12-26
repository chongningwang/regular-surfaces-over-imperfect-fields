/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.TracePowers
public import Surfaces.Eff.ProductVanishing

/-! # Testing product duality on exterior products of invertible sheaves -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.ProductTrace

universe u

variable {k : Type u} [Field k]

theorem transport {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {M N R : X.Modules} (tr : Cohomology R 2 →ₗ[k] k) (e : M ≅ N)
    (h : Function.Bijective (fun b : N ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b 2))) :
    Function.Bijective (fun b : M ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b 2)) := by
  have bij := (cohomologyBaseLinearEquivOfIso k e 2).dualMap.bijective.comp
    (h.comp (Iso.homCongr e (Iso.refl R)).bijective)
  convert bij using 1
  funext b
  ext z
  change tr (cohomologyMapBaseLinear k X b 2 z) =
    tr (cohomologyMapBaseLinear k X (e.inv ≫ b ≫ 𝟙 R) 2
      (cohomologyBaseLinearEquivOfIso k e 2 z))
  rw [cohomologyBaseLinearEquivOfIso_apply, ← LinearMap.comp_apply
    (cohomologyMapBaseLinear k X (e.inv ≫ b ≫ 𝟙 R) 2),
    ← cohomologyMapBaseLinear_comp, Iso.hom_inv_id_assoc, Category.comp_id]

variable (A B : Over (Spec (.of k)))

open LinearSystem Serre

/-- Every point has an affine neighbourhood cut out by a section of this line. -/
@[expose] def AffineSections {Y : Scheme.{u}} (L : InvertibleSheaf Y) : Prop :=
  ∀ x : Y, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s ∧
    IsAffineOpen (L.obj.nonvanishingLocus s)

theorem twisting_line (ha : HasAmpleLine A.left) (hb : HasAmpleLine B.left) :
    ∃ P : InvertibleSheaf (A ⊗ B).left, AffineSections P ∧
      ∀ i : ℕ, ∃ (L : InvertibleSheaf A.left) (M : InvertibleSheaf B.left),
        mk (Ample.power P i).dual = mk (exterior A B L M) := by
  obtain ⟨_, a⟩ := ha
  obtain ⟨_, b⟩ := hb
  obtain ⟨L, I, _, s, cov, aff⟩ := Ample.common a
  obtain ⟨M, J, _, t, cover, af⟩ := Ample.common b
  let u := (fst A B).left
  let v := (snd A B).left
  let P := (InvertibleSheaf.pullback u).obj L
  let Q := (InvertibleSheaf.pullback v).obj M
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _ (product P Q).obj :=
    (product P Q).property
  refine ⟨product P Q, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show u x ∈ ⨆ i, L.obj.nonvanishingLocus (s i) by rw [cov]; trivial)
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show v x ∈ ⨆ j, M.obj.nonvanishingLocus (t j) by rw [cover]; trivial)
    obtain ⟨l, el⟩ := pull_section u L (s i) (aff i)
    obtain ⟨m, em⟩ := pull_section v M (t j) (af j)
    have e : (product P Q).obj.nonvanishingLocus (tmulRight P.obj m l) =
        u ⁻¹ᵁ L.obj.nonvanishingLocus (s i) ⊓ v ⁻¹ᵁ M.obj.nonvanishingLocus (t j) :=
      (tensor_locus P Q m l).trans (congrArg₂ (· ⊓ ·) el em)
    refine ⟨tmulRight P.obj m l, ?_, ?_⟩
    · rw [e]; exact ⟨hi, hj⟩
    · rw [e]; exact affine_rectangle A.hom B.hom (aff i) (af j)
  · intro i
    refine ⟨(Ample.power L i).dual, (Ample.power M i).dual, ?_⟩
    rw [← inv_mk, Ample.power_mk, product_mk, exterior_class, ← inv_mk, ← inv_mk,
      Ample.power_mk, Ample.power_mk, pullback_inv, pullback_inv, pullback_pow, pullback_pow,
      pullback_mk, pullback_mk, mul_pow, mul_inv]

variable {A B} [IsIntegral A.left] [IsIntegral B.left]
    {K : InvertibleSheaf A.left} {L : InvertibleSheaf B.left}

/-- One trace tested only on exterior products suffices for all coherent modules. -/
theorem of_exterior (ha : HasAmpleLine A.left) (hb : HasAmpleLine B.left)
    (ka : TopLine 1 A K) (kb : TopLine 1 B L)
    (perf : let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
            ∃ tr : Cohomology (exterior A B K L).obj 2 →ₗ[k] k,
              ∀ (P : InvertibleSheaf A.left) (Q : InvertibleSheaf B.left),
              Function.Bijective (fun b : (exterior A B P Q).obj ⟶ (exterior A B K L).obj ↦
                tr.comp (cohomologyMapBaseLinear k (A ⊗ B).left b 2))) :
    TopLine 2 (A ⊗ B) (exterior A B K L) := by
  let _ : (A ⊗ B).left.Over (Spec (.of k)) := ⟨(A ⊗ B).hom⟩
  have : IsProper A.hom := ka.1
  have : IsProper B.hom := kb.1
  have h : IsProper (A ⊗ B).hom := by rw [Over.tensorObj_hom]; infer_instance
  refine ⟨h, ?_, ?_⟩
  · exact (dimension_product A.hom B.hom).trans (by rw [ka.2.1, kb.2.1]; norm_num)
  have := isNoetherian_of_finiteType (A ⊗ B).hom
  obtain ⟨P, hp, powers⟩ := twisting_line A B ha hb
  obtain ⟨tr, ht⟩ := perf
  refine TraceExtension.of_powers tr P hp (fun i ↦ ?_) ?_
  · obtain ⟨M, N, e⟩ := powers i
    exact transport tr (mk_eq_mk_iff.mp e).some (ht M N)
  · intro M N _ _ q _
    have : (ShortComplex.kernelSequence q).X₁.IsQuasicoherent := isQuasicoherent_kernel q
    have : Epi (ShortComplex.kernelSequence q).g := ‹Epi q›
    exact cohomologyMap_surjective (S := ShortComplex.kernelSequence q)
      (.mk' (ShortComplex.kernelSequence_exact q) inferInstance inferInstance) 2 3 rfl
      (vanish_three A B ha hb ka.2.1 kb.2.1 _)

end Surfaces.Eff.ProductTrace
