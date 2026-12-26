/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import Eff.Projective
import OrderFive.Geometry
import Surfaces.Red.Duality.SurfaceTrace
import Surfaces.Eff.TracePowers

/-! # Testing trivial surface duality on arbitrarily large twists -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry.LineBundleClass Surfaces.Red
open Red61.Fields Red61.Contraction

namespace Surfaces.Eff.OrderFive

noncomputable section

variable {k : Type} [Field k] {X : Scheme.{0}} [X.Over (Spec (.of k))]

/-- One line with affine section opens suffices. Only a cofinal set of exponents
needs to satisfy the upper bound. -/
def TwistRanks (k : Type) [Field k] (X : Scheme.{0}) [X.Over (Spec (.of k))] : Prop :=
  Nontrivial (Cohomology (InvertibleSheaf.trivial X).obj 2) ∧
    ∃ L : InvertibleSheaf X,
      (∀ x : X, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s ∧
        IsAffineOpen (L.obj.nonvanishingLocus s)) ∧
      ∀ b : ℕ, ∃ i ≥ b,
        Module.finrank k (Cohomology (Ample.power L i).dual.obj 2) ≤
          Module.finrank k (Cohomology (Ample.power L i).obj 0)

private theorem cancel (L : InvertibleSheaf X) :
    mk L.dual * mk L = mk (InvertibleSheaf.trivial X) := by
  rw [← inv_mk, inv_mul_cancel, mk_trivial]

open Surfaces.Red.Trace

/-- Any nonzero trace gives the reverse inequality, even before duality is known. -/
theorem sections_le (h : RegularSurface k X) (L M W : InvertibleSheaf X)
    (tr : Cohomology W.obj 2 →ₗ[k] k) (ne : tr ≠ 0) (eq : mk L * mk M = mk W) :
    Module.finrank k (Cohomology M.obj 0) ≤ Module.finrank k (Cohomology L.obj 2) := by
  have := h.integral
  have := h.coherent_finite L.obj 2
  have surj := TopTrace.surjective k L W (fun I _ ↦ h.vanish_restriction W I)
  obtain ⟨e⟩ := mk_eq_mk_iff.mp ((mk_tensorProduct L M).trans eq)
  let i := (InvertibleSheaf.tensorProductObjIso L M).symm ≪≫ e
  let F : Γ(M.obj, ⊤) →ₗ[k] Module.Dual k (Cohomology L.obj 2) :=
    { toFun := fun s ↦ tr.comp (cohomologyMapBaseLinear k X (multiply L M s ≫ i.hom) 2)
      map_add' := fun s t ↦ by
        rw [multiply_add, Preadditive.add_comp, cohomologyMapBaseLinear_add, LinearMap.comp_add]
      map_smul' := fun r s ↦ by
        rw [base_smul_globalSections, multiply_smul, Category.assoc, cohomologyMapBaseLinear_comp]
        ext z
        simp only [LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply]
        rw [← LinearMap.map_smul, ← LinearMap.map_smul, base_smul_cohomology, cohomology_smul]
        simp only [cohomologyMapBaseLinear_apply] }
  let g := fun s : Γ(M.obj, ⊤) ↦ multiply L M s ≫ i.hom
  have bij : Function.Bijective g :=
    (Iso.homCongr (Iso.refl L.obj) i).bijective.comp (multiply_bijective L M)
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro s hs
    by_cases zero : g s = 0
    · apply bij.1
      rw [zero]
      apply add_left_cancel (a := g 0)
      unfold g
      rw [add_zero, ← Preadditive.add_comp, ← multiply_add, add_zero]
    · apply (ne _).elim
      ext x
      obtain ⟨y, rfl⟩ := surj (g s) zero x
      exact DFunLike.congr_fun hs y
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq] at bound
  rw [finrank_cohomology_zero_eq_finrank_globalSections]
  exact bound

theorem trivial_iff_ranks (h : RegularSurface k X) :
    IsCanonical k X (InvertibleSheaf.trivial X) ↔ TwistRanks k X := by
  have := h.proper
  have := h.integral
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let W := InvertibleSheaf.trivial X
  have := h.coherent_finite W.obj 2
  constructor
  · intro can
    have one := Trace.ranks W W h can (by rw [show mk W = 1 from mk_trivial, one_mul])
    rw [finrank_cohomology_zero_trivial_eq_one_of_surjective k h.constants.2] at one
    obtain ⟨a,amp⟩ := h.ample
    obtain ⟨L, I, _, s, cov, aff⟩ := Ample.common amp
    refine ⟨Module.finrank_pos_iff.mp (show 0 < Module.finrank k (Cohomology W.obj 2) by
      rw [one]; decide), L, ?_, fun b ↦ ⟨b, le_rfl, (Trace.ranks _ _ h can (cancel _)).le⟩⟩
    intro x
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ ⨆ i, L.obj.nonvanishingLocus (s i) by rw [cov]; trivial)
    exact ⟨s i, hi, aff i⟩
  rintro ⟨nz,L,aff,dim⟩
  have : Nontrivial (Module.Dual k (Cohomology W.obj 2)) :=
    Module.finrank_pos_iff.mp (by rw [Subspace.dual_finrank_eq]; exact Module.finrank_pos)
  obtain ⟨tr,ne⟩ := exists_ne (0 : Module.Dual k (Cohomology W.obj 2))
  refine TraceExtension.of_cofinal_powers tr L aff (fun b ↦ ?_) ?_
  · obtain ⟨i, hi, eq⟩ := dim b
    have test (P : InvertibleSheaf X)
        (d : Module.finrank k (Cohomology P.dual.obj 2) =
          Module.finrank k (Cohomology P.obj 0)) :
        Function.Bijective (fun f : P.dual.obj ⟶ W.obj ↦
          tr.comp (cohomologyMapBaseLinear k X f 2)) := by
      have := h.coherent_finite P.dual.obj 2
      have := h.coherent_finite P.obj 0
      exact TopTrace.perfect_line P.dual P W tr ne (cancel P)
        (TopTrace.surjective k P.dual W (fun I _ ↦ h.vanish_restriction W I)) d
    exact ⟨i, hi, test _ (le_antisymm eq (sections_le h _ _ W tr ne (cancel _)))⟩
  · intro M N _ _ q _
    have : (ShortComplex.kernelSequence q).X₁.IsQuasicoherent := isQuasicoherent_kernel q
    have : Epi (ShortComplex.kernelSequence q).g := ‹Epi q›
    exact cohomologyMap_surjective (S := ShortComplex.kernelSequence q)
      (.mk' (ShortComplex.kernelSequence_exact q) inferInstance inferInstance) 2 3 rfl
      (h.vanish_three _)

private local instance : S.Over (Spec (.of ell)) := ⟨sToBase⟩

theorem regularS : RegularSurface ell S :=
  ⟨s_integral, s_dimension, s_stalk_regular, s_proper,
    legacy_projective (X := S) (k := ell) s_proper _root_.Eff.s_projective,
    s_globalScalarMap_bijective⟩

def SRanks : Prop := TwistRanks ell S

end
end Surfaces.Eff.OrderFive
