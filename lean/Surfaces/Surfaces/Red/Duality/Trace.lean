/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Cover
public import Surfaces.Red.Duality.Representing
public import TauCeti.AlgebraicGeometry.LineBundle.Dual

/-! # Top-degree rank duality for line bundles from the canonical trace -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass Opposite

namespace Surfaces.Red.Trace

universe u

variable {X : Scheme.{u}} (L M : InvertibleSheaf X)

@[expose] def multiply (s : Γ(M.obj, ⊤)) : L.obj ⟶ L.obj ⊗ M.obj :=
  (ρ_ L.obj).inv ≫ L.obj ◁ (M.obj.unitHomEquiv.symm (M.obj.sectionsEquivTop.symm s))

theorem multiply_app (s : Γ(M.obj, ⊤)) (U : X.Opens) (t : Γ(L.obj, U)) :
    (multiply L M s).app U t = tmulRight L.obj (M.obj.presheaf.map U.leTop.op s) t := by
  let σ : 𝟙_ X.Modules ⟶ M.obj := M.obj.unitHomEquiv.symm (M.obj.sectionsEquivTop.symm s)
  change ((ρ_ L.obj).inv ≫ L.obj ◁ σ).app U t = _
  rw [Hom.comp_app, ConcreteCategory.comp_apply, rightUnitor_inv_app_eq_tmulRight]
  refine (whiskerLeft_app_tmulRight L.obj σ _ t).trans ?_
  have h1 : σ.app U (1 : Γ(X, U)) = M.obj.presheaf.map U.leTop.op s := by
    have h := TauCeti.SheafOfModules.unitHomEquiv_symm_val_app (M.obj.sectionsEquivTop.symm s)
      (op U) (1 : Γ(X, U))
    rw [PresheafOfModules.sections.eval, sectionsEquivTop_symm_val] at h
    exact h.trans (one_smul (X.ringCatSheaf.obj.obj (op U)) _)
  rw [h1]

theorem multiply_bijective : Function.Bijective (multiply L M) := by
  have : (tensorRight L.obj).IsEquivalence := by
    rw [← L.tensorRightDualEquivalence_inverse]
    infer_instance
  have : (tensorLeft L.obj).IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight L.obj).symm
  let F := tensorLeft L.obj
  let e : (𝟙_ X.Modules ⟶ M.obj) ≃ (F.obj (𝟙_ X.Modules) ⟶ F.obj M.obj) :=
    (Functor.FullyFaithful.ofFullyFaithful F).homEquiv
  let d := (M.obj.sectionsEquivTop.symm.trans M.obj.unitHomEquiv.symm).trans e
  have h := (d.trans (Iso.homCongr (ρ_ L.obj) (Iso.refl _))).bijective
  change Function.Bijective (fun s ↦ (ρ_ L.obj).inv ≫ d s ≫ 𝟙 (L.obj ⊗ M.obj)) at h
  have eq : (fun s ↦ (ρ_ L.obj).inv ≫ d s ≫ 𝟙 (L.obj ⊗ M.obj)) = multiply L M := by
    funext s
    exact congrArg ((ρ_ L.obj).inv ≫ ·) (Category.comp_id (d s))
  exact eq ▸ h

theorem multiply_add (s t : Γ(M.obj, ⊤)) :
    multiply L M (s + t) = multiply L M s + multiply L M t := by
  ext U z
  rw [Hom.add_app]
  change _ = (multiply L M s).app U z + (multiply L M t).app U z
  rw [multiply_app, multiply_app, multiply_app, map_add, tmulRight_add]

theorem multiply_smul (r : Γ(X, ⊤)) (s : Γ(M.obj, ⊤)) :
    multiply L M (r • s) = L.obj.globalSectionsSmul r ≫ multiply L M s := by
  ext U z
  rw [Hom.comp_app, ConcreteCategory.comp_apply, multiply_app, multiply_app, map_smul,
    tmulRight_smul, globalSectionsSmul_app]
  rw [smul_apply, LinearMap.map_smul]

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] {ω : InvertibleSheaf X}

/-- Test a representing trace on a line bundle and its complementary factor. -/
theorem ranks_of_trace {n : ℕ} [FiniteDimensional k (Cohomology L.obj n)]
    (can : TraceDuality k X n ω.obj) (eq : mk L * mk M = mk ω) :
    Module.finrank k (Cohomology L.obj n) = Module.finrank k (Cohomology M.obj 0) := by
  obtain ⟨tr, perfect⟩ := can
  obtain ⟨e⟩ := mk_eq_mk_iff.mp ((mk_tensorProduct L M).trans eq)
  let i := (InvertibleSheaf.tensorProductObjIso L M).symm ≪≫ e
  let F : Γ(M.obj, ⊤) →ₗ[k] Module.Dual k (Cohomology L.obj n) :=
    { toFun := fun s ↦ tr.comp (cohomologyMapBaseLinear k X (multiply L M s ≫ i.hom) n)
      map_add' := fun s t ↦ by
        rw [multiply_add, Preadditive.add_comp, cohomologyMapBaseLinear_add, LinearMap.comp_add]
      map_smul' := fun r s ↦ by
        rw [base_smul_globalSections, multiply_smul, Category.assoc, cohomologyMapBaseLinear_comp]
        ext z
        simp only [LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply]
        rw [← LinearMap.map_smul, ← LinearMap.map_smul, base_smul_cohomology, cohomology_smul]
        simp only [cohomologyMapBaseLinear_apply] }
  have bij : Function.Bijective F :=
    (perfect L.obj inferInstance).comp
      ((Iso.homCongr (Iso.refl L.obj) i).bijective.comp (multiply_bijective L M))
  rw [finrank_cohomology_zero_eq_finrank_globalSections,
    (LinearEquiv.ofBijective F bij).finrank_eq, Subspace.dual_finrank_eq]

theorem ranks (h : RegularSurface k X) (can : IsCanonical k X ω) (eq : mk L * mk M = mk ω) :
    Module.finrank k (Cohomology L.obj 2) = Module.finrank k (Cohomology M.obj 0) := by
  have := h.coherent_finite L.obj 2
  exact ranks_of_trace L M can eq

end Surfaces.Red.Trace
