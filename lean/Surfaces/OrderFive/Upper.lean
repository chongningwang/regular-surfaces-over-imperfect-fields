/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.GlobalRepresentative

/-! # The upper bound and top duality on the covering surface -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive

open Residue TauCeti.AlgebraicGeometry.LineBundleClass Surfaces.Red
open Surfaces.Red.Trace _root_.Eff

noncomputable section

open Surfaces.Eff.ProductTrace TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory
set_option backward.isDefEq.respectTransparency false

private local instance : S.Over (Spec (.of ell)) := ⟨sToBase⟩

private local instance : Y.Over (Spec (.of ell)) := ⟨yToBase⟩

def evaluate (z : torusRing) : Γ(S, center) →+ ell where
  toFun r := res (z.val * raw (readEquiv r))
  map_add' := by intros; simp [raw, mul_add]
  map_zero' := by simp [raw]

theorem evaluate_scalar (z : torusRing) (c : ell) (r : Γ(S, center)) :
    evaluate z (S.presheaf.map center.leTop.op (baseRingToGlobalSections ell S c) * r) =
      c * evaluate z r := by
  simp only [evaluate, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, read_scalar]
  change res (z.val * (includeK (c : k) * raw (readEquiv r))) = _
  rw [mul_left_comm]
  exact res_scalar c _

def pairing (z : torusRing) (P Q : InvertibleSheaf S)
    (i : P.obj ⊗ Q.obj ≅ 𝟙_ S.Modules) :
    Γ(Q.obj, ⊤) →ₗ[ell] (Γ(P.obj, center) → ell) where
  toFun s m := evaluate z ((Surfaces.Red.Trace.multiply P Q s ≫ i.hom).app center m)
  map_add' s t := by
    funext m
    rw [multiply_add, Preadditive.add_comp, Hom.add_app]
    exact map_add (evaluate z) _ _
  map_smul' c s := by
    funext m
    rw [base_smul_globalSections, multiply_smul, Category.assoc, Hom.comp_app,
      ConcreteCategory.comp_apply, globalSectionsSmul_app, smul_apply, Hom.app_smul]
    exact evaluate_scalar z c _

theorem s_upper (Q : InvertibleSheaf S) :
    Module.finrank ell (Cohomology Q.dual.obj 2) ≤ Module.finrank ell (Cohomology Q.obj 0) := by
  let P := Q.dual
  obtain ⟨z, hz⟩ := fourth_onto 1
  obtain ⟨e⟩ := mk_eq_one_iff.mp (show mk (P.tensorProduct Q) = 1 by
    rw [mk_tensorProduct, show mk P = (mk Q)⁻¹ from (inv_mk Q).symm, inv_mul_cancel])
  let i := (InvertibleSheaf.tensorProductObjIso P Q).symm ≪≫ e
  let A : Module.Dual ell (Cohomology P.obj 2) →ₗ[ell] (Γ(P.obj, center) → ell) :=
    { toFun := fun f m ↦ f (rows.twice P.obj cols m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have inj : Function.Injective A := by
    intro f g eq
    apply LinearMap.ext
    intro x
    obtain ⟨m, rfl⟩ := onto P.obj x
    exact congrFun eq m
  have sub : LinearMap.range A ≤ LinearMap.range (pairing z P Q i) := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨p, hp⟩ := global_rep f z hz
    have bij : Function.Bijective (fun s ↦ Surfaces.Red.Trace.multiply P Q s ≫ i.hom) :=
      (Iso.homCongr (Iso.refl P.obj) i).bijective.comp (multiply_bijective P Q)
    obtain ⟨s, rfl⟩ := bij.surjective p
    exact ⟨s, funext hp⟩
  have := regularS.coherent_finite Q.obj 0
  have : Module.Finite ell Γ(Q.obj, ⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv ell S Q.obj)
  have h := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le _)
  rw [LinearMap.finrank_range_of_inj inj, Subspace.dual_finrank_eq] at h
  rw [finrank_cohomology_zero_eq_finrank_globalSections]
  exact h

theorem upper : UpperBound := by
  have := regularS.proper
  have := regularS.integral
  have := isNoetherian_of_finiteType (S ↘ Spec (.of ell))
  obtain ⟨a, amp⟩ := regularS.ample
  obtain ⟨P, I, _, s, cov, aff⟩ := Ample.common amp
  refine ⟨P, ?_, fun b ↦ ⟨b, le_rfl, s_upper _⟩⟩
  intro x
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show x ∈ ⨆ i, P.obj.nonvanishingLocus (s i) by rw [cov]; trivial)
  exact ⟨s i, hi, aff i⟩

theorem sDuality : SDuality := sDuality_iff_upper.mpr upper

theorem canonical_line : ∃ W : InvertibleSheaf Y, IsCanonical ell Y W := line sDuality

theorem of_line_comparison
    (cmp : ∀ W : InvertibleSheaf Y, IsCanonical ell Y W → Nonempty (yOmega ≅ W.obj)) :
    YDuality := of_comparison sDuality cmp

end
end Surfaces.Eff.OrderFive
