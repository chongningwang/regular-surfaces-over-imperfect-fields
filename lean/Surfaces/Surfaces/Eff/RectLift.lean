/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RectSections

/-! # Reading products of first cohomology classes on an affine rectangle -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


open scoped TensorProduct

variable {X Y Z S : Scheme.{u}} {p : Z ⟶ X} {q : Z ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S}
    (M : X.Modules) (N : Y.Modules) {U : X.Opens} {V : Y.Opens} {W : Z.Opens}
    [M.IsQuasicoherent] [N.IsQuasicoherent]

theorem tile_induction [IsAffine S] (H : IsPullback p q a b)
    (hu : IsAffineOpen U) (hv : IsAffineOpen V) (hw : IsAffineOpen W)
    (e : W = p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V) (P : Γ(PairCover.coeff p q M N, W) → Prop)
    (gen : ∀ s t, P (tile M N (p := p) (q := q)
      (e.le.trans inf_le_left) (e.le.trans inf_le_right) s t))
    (add : ∀ x y, P x → P y → P (x + y)) (z : Γ(PairCover.coeff p q M N, W)) : P z := by
  obtain ⟨d, hd⟩ := rectangle_equiv M N H hu hv hw e
  obtain ⟨x, rfl⟩ := d.surjective z
  induction x using TensorProduct.inductionOn with
  | tmul s t => rw [hd]; exact gen s t
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} (C : PairCover X) (D : PairCover Y)

omit [M.IsQuasicoherent] in
theorem first_scalar (hf : X ↘ Spec (.of k) = f) (r : Γ(Spec (.of k), ⊤)) (s : Γ(M, C.both)) :
    C.first M (f.appLE ⊤ C.both le_top r • s) =
      (show k from (Scheme.ΓSpecIso (.of k)).hom r) • C.first M s := by
  rw [base_smul_cohomology, ← C.first_smul, baseRingToGlobalSections_apply, hf]
  have eq : (Scheme.ΓSpecIso (.of k)).inv ((Scheme.ΓSpecIso (.of k)).hom r) = r :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).hom_inv_id r
  rw [eq]
  rfl

theorem read_tile (H : IsPullback p q f g)
    (hf : X ↘ Spec (.of k) = f) (hg : Y ↘ Spec (.of k) = g)
    (hu : IsAffineOpen C.both) (hv : IsAffineOpen D.both) (hw : IsAffineOpen W)
    (e : W = p ⁻¹ᵁ C.both ⊓ q ⁻¹ᵁ D.both) :
    ∃ F : Γ(PairCover.coeff p q M N, W) →+ (Cohomology M 1 ⊗[k] Cohomology N 1),
      ∀ s t, F (tile M N (p := p) (q := q) (e.le.trans inf_le_left)
        (e.le.trans inf_le_right) s t) = C.first M s ⊗ₜ[k] D.first N t := by
  let : Module Γ(Spec (.of k), ⊤) Γ(M, C.both) := Module.compHom _ (f.appLE ⊤ C.both le_top).hom
  let : Module Γ(Spec (.of k), ⊤) Γ(N, D.both) := Module.compHom _ (g.appLE ⊤ D.both le_top).hom
  let B : Γ(M, C.both) →+ Γ(N, D.both) →+ (Cohomology M 1 ⊗[k] Cohomology N 1) :=
    AddMonoidHom.mk' (fun s ↦ AddMonoidHom.mk' (fun t ↦ C.first M s ⊗ₜ[k] D.first N t)
      (fun x y ↦ by rw [map_add, TensorProduct.tmul_add])) (by
        intro x y
        ext t
        change C.first M (x + y) ⊗ₜ[k] D.first N t = _
        rw [map_add, TensorProduct.add_tmul]
        rfl)
  have bal (r : Γ(Spec (.of k), ⊤)) (s : Γ(M, C.both)) (t : Γ(N, D.both)) :
      B (r • s) t = B s (r • t) := by
    change C.first M (f.appLE ⊤ C.both le_top r • s) ⊗ₜ[k] D.first N t =
      C.first M s ⊗ₜ[k] D.first N (g.appLE ⊤ D.both le_top r • t)
    rw [first_scalar M C hf, first_scalar N D hg, TensorProduct.smul_tmul]
  obtain ⟨d, hd⟩ := rectangle_equiv M N H hu hv hw e
  refine ⟨(TensorProduct.liftAddHom B bal).comp d.symm.toAddMonoidHom, fun s t ↦ ?_⟩
  rw [← hd, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
    TensorProduct.liftAddHom_tmul]
  rfl

end Surfaces.Eff.ProductTrace
