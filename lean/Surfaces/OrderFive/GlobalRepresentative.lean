/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.TorusFunctional
import OrderFive.Extend

/-! # A global map representing a top cohomology functional -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

open Surfaces.Eff.ProductTrace TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory
set_option backward.isDefEq.respectTransparency false

private local instance : S.Over (Spec (.of ell)) := ⟨sToBase⟩

theorem equal (x y : B) (h : ∀ z : torusRing,
    res (z.val * raw x) = res (z.val * raw y)) : x = y := by
  apply Subtype.ext
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply sep (torusRing.sub_mem x.property y.property)
  intro z hz
  rw [mul_sub, map_sub, sub_eq_zero]
  exact h ⟨z, hz⟩

variable {M : S.Modules} [M.IsQuasicoherent] (f : Module.Dual ell (Cohomology M 2))

def onTorus : Γ(M, center) →ₗ[Γ(S, center)] Γ(S, center) where
  toFun m := readEquiv.symm (rep f m)
  map_add' m n := by
    rw [← readEquiv.symm.map_add]
    apply congrArg readEquiv.symm
    apply equal
    intro z
    change _ = res (z.val * (raw (rep f m) + raw (rep f n)))
    rw [mul_add, map_add, spec, spec, spec, test_add]
  map_smul' r m := by
    rw [RingHom.id_apply, smul_eq_mul]
    apply readEquiv.injective
    rw [readEquiv.map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    apply equal
    intro z
    change _ = res (z.val * (raw (readEquiv r) * raw (rep f m)))
    rw [spec, test_mul, ← mul_assoc]
    exact (spec f m (z * up (readEquiv r))).symm

theorem torus_regular (i : Fin 4) (m : Γ(M, U i)) :
    ∃ r, Extension.fn (center_le i) r = onTorus f (Extension.sec M (center_le i) m) := by
  have h := rep_chart f i m
  obtain ⟨r, hr⟩ := lift_pair i i _ (inf_idem _).symm (center_le i)
    (rep f (ProductTrace.restrict M (center_le i) m)) (by rwa [pair, sup_idem])
  exact ⟨r, readEquiv.eq_symm_apply.mpr hr⟩

theorem global_rep (z : torusRing) (hz : fourth z = 1) :
    ∃ p : M ⟶ 𝟙_ S.Modules, ∀ m : Γ(M, center),
      res (z.val * raw (readEquiv (p.app center m))) = f (rows.twice M cols m) := by
  have := regularS.integral
  have : Nonempty center := by
    rw [center_eq]
    exact ⟨⟨torusMap (genericPoint _), _, rfl⟩⟩
  have cov : ⨆ i, U i = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, p, rfl⟩ := quotientAtlas.chartInclusion_cover x
    exact (le_iSup U i) ⟨p, rfl⟩
  obtain ⟨p, hp⟩ := Extension.extend center_affine (onTorus f) U affine cov center_le
    (torus_regular f)
  refine ⟨p, fun m ↦ ?_⟩
  rw [hp]
  change res (z.val * raw (readEquiv (readEquiv.symm (rep f m)))) = _
  rw [RingEquiv.apply_symm_apply, spec]
  change f (rows.twice M cols (act z • m)) = _
  rw [act, hz, map_one, one_smul]

end
end Surfaces.Eff.OrderFive.Residue
